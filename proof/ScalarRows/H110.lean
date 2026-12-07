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
/-- Fully split scalar CSR row 144646, above 830153. -/
theorem row_144646 : ordinaryPi (FullData.A.row (144646 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 830153) := ⟨Elkies28.K28Z018.datum589.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144646 : Fin 149155) 830153
    Elkies28.K28Z018.datum589.translatedRoot Elkies28.K28Z018.datum590.translatedRoot Elkies28.K28Z018.datum591.translatedRoot
    Elkies28.K28Z018.datum589.exponent Elkies28.K28Z018.datum590.exponent Elkies28.K28Z018.datum591.exponent
    Elkies28.K28Z018.datum589.root Elkies28.K28Z018.datum590.root Elkies28.K28Z018.datum591.root
    66006 66007 66008
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum589 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum589 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum589 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum589 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum589 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66006, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum590 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum590 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum590 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum590 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum590 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum591 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum591 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum591 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum591 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum591 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66008, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144646) =
      [(66006, 2), (66007, 2), (66008, 2)])

/-- Fully split scalar CSR row 144647, above 830257. -/
theorem row_144647 : ordinaryPi (FullData.A.row (144647 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 830257) := ⟨Elkies28.K28Z018.datum597.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144647 : Fin 149155) 830257
    Elkies28.K28Z018.datum597.translatedRoot Elkies28.K28Z018.datum598.translatedRoot Elkies28.K28Z018.datum599.translatedRoot
    Elkies28.K28Z018.datum597.exponent Elkies28.K28Z018.datum598.exponent Elkies28.K28Z018.datum599.exponent
    Elkies28.K28Z018.datum597.root Elkies28.K28Z018.datum598.root Elkies28.K28Z018.datum599.root
    66014 66015 66016
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum597 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum597 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum597 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum597 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum597 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum598 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum598 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum598 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum598 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum598 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66015, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum599 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum599 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum599 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum599 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum599 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66016, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144647) =
      [(66014, 2), (66015, 2), (66016, 2)])

/-- Fully split scalar CSR row 144648, above 830413. -/
theorem row_144648 : ordinaryPi (FullData.A.row (144648 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 830413) := ⟨Elkies28.K28Z018.datum605.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144648 : Fin 149155) 830413
    Elkies28.K28Z018.datum605.translatedRoot Elkies28.K28Z018.datum606.translatedRoot Elkies28.K28Z018.datum607.translatedRoot
    Elkies28.K28Z018.datum605.exponent Elkies28.K28Z018.datum606.exponent Elkies28.K28Z018.datum607.exponent
    Elkies28.K28Z018.datum605.root Elkies28.K28Z018.datum606.root Elkies28.K28Z018.datum607.root
    66022 66023 66024
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum605 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum605 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum605 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum605 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum605 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum606 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum606 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum606 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum606 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum606 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum607 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum607 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum607 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum607 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum607 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66024, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144648) =
      [(66022, 2), (66023, 2), (66024, 2)])

/-- Fully split scalar CSR row 144649, above 830419. -/
theorem row_144649 : ordinaryPi (FullData.A.row (144649 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 830419) := ⟨Elkies28.K28Z018.datum608.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144649 : Fin 149155) 830419
    Elkies28.K28Z018.datum608.translatedRoot Elkies28.K28Z018.datum609.translatedRoot Elkies28.K28Z018.datum610.translatedRoot
    Elkies28.K28Z018.datum608.exponent Elkies28.K28Z018.datum609.exponent Elkies28.K28Z018.datum610.exponent
    Elkies28.K28Z018.datum608.root Elkies28.K28Z018.datum609.root Elkies28.K28Z018.datum610.root
    66025 66026 66027
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum608 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum608 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum608 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum608 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum608 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum609 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum609 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum609 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum609 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum609 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66026, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum610 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum610 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum610 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66027, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144649) =
      [(66025, 2), (66026, 2), (66027, 2)])

/-- Fully split scalar CSR row 144650, above 830513. -/
theorem row_144650 : ordinaryPi (FullData.A.row (144650 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 830513) := ⟨Elkies28.K28Z018.datum614.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144650 : Fin 149155) 830513
    Elkies28.K28Z018.datum614.translatedRoot Elkies28.K28Z018.datum615.translatedRoot Elkies28.K28Z018.datum616.translatedRoot
    Elkies28.K28Z018.datum614.exponent Elkies28.K28Z018.datum615.exponent Elkies28.K28Z018.datum616.exponent
    Elkies28.K28Z018.datum614.root Elkies28.K28Z018.datum615.root Elkies28.K28Z018.datum616.root
    66031 66032 66033
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum614 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum614 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum614 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum614 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum614 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum615 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum615 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum615 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum615 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum615 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum616 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum616 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum616 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66033, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144650) =
      [(66031, 2), (66032, 2), (66033, 2)])

/-- Fully split scalar CSR row 144651, above 830591. -/
theorem row_144651 : ordinaryPi (FullData.A.row (144651 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 830591) := ⟨Elkies28.K28Z018.datum621.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144651 : Fin 149155) 830591
    Elkies28.K28Z018.datum621.translatedRoot Elkies28.K28Z018.datum622.translatedRoot Elkies28.K28Z018.datum623.translatedRoot
    Elkies28.K28Z018.datum621.exponent Elkies28.K28Z018.datum622.exponent Elkies28.K28Z018.datum623.exponent
    Elkies28.K28Z018.datum621.root Elkies28.K28Z018.datum622.root Elkies28.K28Z018.datum623.root
    66038 66039 66040
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum621 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum621 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum621 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum622 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum622 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum622 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum623 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum623 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum623 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum623 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum623 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66040, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144651) =
      [(66038, 2), (66039, 2), (66040, 2)])

/-- Fully split scalar CSR row 144652, above 830729. -/
theorem row_144652 : ordinaryPi (FullData.A.row (144652 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 830729) := ⟨Elkies28.K28Z018.datum628.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144652 : Fin 149155) 830729
    Elkies28.K28Z018.datum628.translatedRoot Elkies28.K28Z018.datum629.translatedRoot Elkies28.K28Z018.datum630.translatedRoot
    Elkies28.K28Z018.datum628.exponent Elkies28.K28Z018.datum629.exponent Elkies28.K28Z018.datum630.exponent
    Elkies28.K28Z018.datum628.root Elkies28.K28Z018.datum629.root Elkies28.K28Z018.datum630.root
    66045 66046 66047
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum628 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum628 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum628 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum628 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum628 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum629 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum629 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum629 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum629 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum629 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum630 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum630 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum630 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum630 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum630 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66047, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144652) =
      [(66045, 2), (66046, 2), (66047, 2)])

/-- Fully split scalar CSR row 144653, above 830861. -/
theorem row_144653 : ordinaryPi (FullData.A.row (144653 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 830861) := ⟨Elkies28.K28Z018.datum638.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144653 : Fin 149155) 830861
    Elkies28.K28Z018.datum638.translatedRoot Elkies28.K28Z018.datum639.translatedRoot Elkies28.K28Z018.datum640.translatedRoot
    Elkies28.K28Z018.datum638.exponent Elkies28.K28Z018.datum639.exponent Elkies28.K28Z018.datum640.exponent
    Elkies28.K28Z018.datum638.root Elkies28.K28Z018.datum639.root Elkies28.K28Z018.datum640.root
    66055 66056 66057
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum638 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum638 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum638 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum638 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum638 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum639 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum639 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum639 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum639 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum639 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum640 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum640 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum640 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum640 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum640 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66057, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144653) =
      [(66055, 2), (66056, 2), (66057, 2)])

/-- Fully split scalar CSR row 144654, above 830891. -/
theorem row_144654 : ordinaryPi (FullData.A.row (144654 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 830891) := ⟨Elkies28.K28Z018.datum642.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144654 : Fin 149155) 830891
    Elkies28.K28Z018.datum642.translatedRoot Elkies28.K28Z018.datum643.translatedRoot Elkies28.K28Z018.datum644.translatedRoot
    Elkies28.K28Z018.datum642.exponent Elkies28.K28Z018.datum643.exponent Elkies28.K28Z018.datum644.exponent
    Elkies28.K28Z018.datum642.root Elkies28.K28Z018.datum643.root Elkies28.K28Z018.datum644.root
    66059 66060 66061
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum642 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum642 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum642 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum643 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum643 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum643 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum644 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum644 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum644 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66061, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144654) =
      [(66059, 2), (66060, 2), (66061, 2)])

/-- Fully split scalar CSR row 144655, above 830989. -/
theorem row_144655 : ordinaryPi (FullData.A.row (144655 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 830989) := ⟨Elkies28.K28Z018.datum650.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144655 : Fin 149155) 830989
    Elkies28.K28Z018.datum650.translatedRoot Elkies28.K28Z018.datum651.translatedRoot Elkies28.K28Z018.datum652.translatedRoot
    Elkies28.K28Z018.datum650.exponent Elkies28.K28Z018.datum651.exponent Elkies28.K28Z018.datum652.exponent
    Elkies28.K28Z018.datum650.root Elkies28.K28Z018.datum651.root Elkies28.K28Z018.datum652.root
    66067 66068 66069
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum650 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum650 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum650 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum651 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum651 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum651 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum651 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum651 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum652 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum652 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum652 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66069, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144655) =
      [(66067, 2), (66068, 2), (66069, 2)])

/-- Fully split scalar CSR row 144656, above 831031. -/
theorem row_144656 : ordinaryPi (FullData.A.row (144656 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 831031) := ⟨Elkies28.K28Z018.datum653.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144656 : Fin 149155) 831031
    Elkies28.K28Z018.datum653.translatedRoot Elkies28.K28Z018.datum654.translatedRoot Elkies28.K28Z018.datum655.translatedRoot
    Elkies28.K28Z018.datum653.exponent Elkies28.K28Z018.datum654.exponent Elkies28.K28Z018.datum655.exponent
    Elkies28.K28Z018.datum653.root Elkies28.K28Z018.datum654.root Elkies28.K28Z018.datum655.root
    66070 66071 66072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum653 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum653 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum653 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum654 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum654 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum654 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum655 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum655 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum655 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144656) =
      [(66070, 2), (66071, 2), (66072, 2)])

/-- Fully split scalar CSR row 144657, above 831109. -/
theorem row_144657 : ordinaryPi (FullData.A.row (144657 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 831109) := ⟨Elkies28.K28Z018.datum660.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144657 : Fin 149155) 831109
    Elkies28.K28Z018.datum660.translatedRoot Elkies28.K28Z018.datum661.translatedRoot Elkies28.K28Z018.datum662.translatedRoot
    Elkies28.K28Z018.datum660.exponent Elkies28.K28Z018.datum661.exponent Elkies28.K28Z018.datum662.exponent
    Elkies28.K28Z018.datum660.root Elkies28.K28Z018.datum661.root Elkies28.K28Z018.datum662.root
    66077 66078 66079
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum660 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum660 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum660 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum660 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum660 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum661 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum661 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum661 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum661 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum661 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum662 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum662 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum662 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum662 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum662 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66079, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144657) =
      [(66077, 2), (66078, 2), (66079, 2)])

/-- Fully split scalar CSR row 144658, above 831167. -/
theorem row_144658 : ordinaryPi (FullData.A.row (144658 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 831167) := ⟨Elkies28.K28Z018.datum665.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144658 : Fin 149155) 831167
    Elkies28.K28Z018.datum665.translatedRoot Elkies28.K28Z018.datum666.translatedRoot Elkies28.K28Z018.datum667.translatedRoot
    Elkies28.K28Z018.datum665.exponent Elkies28.K28Z018.datum666.exponent Elkies28.K28Z018.datum667.exponent
    Elkies28.K28Z018.datum665.root Elkies28.K28Z018.datum666.root Elkies28.K28Z018.datum667.root
    66082 66083 66084
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum665 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum665 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum665 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum665 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum665 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum666 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum666 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum666 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum667 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum667 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum667 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum667 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum667 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66084, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144658) =
      [(66082, 2), (66083, 2), (66084, 2)])

/-- Fully split scalar CSR row 144659, above 831329. -/
theorem row_144659 : ordinaryPi (FullData.A.row (144659 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 831329) := ⟨Elkies28.K28Z018.datum673.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144659 : Fin 149155) 831329
    Elkies28.K28Z018.datum673.translatedRoot Elkies28.K28Z018.datum674.translatedRoot Elkies28.K28Z018.datum675.translatedRoot
    Elkies28.K28Z018.datum673.exponent Elkies28.K28Z018.datum674.exponent Elkies28.K28Z018.datum675.exponent
    Elkies28.K28Z018.datum673.root Elkies28.K28Z018.datum674.root Elkies28.K28Z018.datum675.root
    66090 66091 66092
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum673 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum673 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum673 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum673 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum673 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum674 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum674 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum674 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum675 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum675 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum675 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66092, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144659) =
      [(66090, 2), (66091, 2), (66092, 2)])

/-- Fully split scalar CSR row 144660, above 831367. -/
theorem row_144660 : ordinaryPi (FullData.A.row (144660 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 831367) := ⟨Elkies28.K28Z018.datum677.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144660 : Fin 149155) 831367
    Elkies28.K28Z018.datum677.translatedRoot Elkies28.K28Z018.datum678.translatedRoot Elkies28.K28Z018.datum679.translatedRoot
    Elkies28.K28Z018.datum677.exponent Elkies28.K28Z018.datum678.exponent Elkies28.K28Z018.datum679.exponent
    Elkies28.K28Z018.datum677.root Elkies28.K28Z018.datum678.root Elkies28.K28Z018.datum679.root
    66094 66095 66096
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum677 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum677 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum677 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum677 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum677 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum678 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum678 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum678 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum678 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum678 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum679 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum679 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum679 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum679 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum679 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66096, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144660) =
      [(66094, 2), (66095, 2), (66096, 2)])

/-- Fully split scalar CSR row 144661, above 831503. -/
theorem row_144661 : ordinaryPi (FullData.A.row (144661 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 831503) := ⟨Elkies28.K28Z018.datum685.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144661 : Fin 149155) 831503
    Elkies28.K28Z018.datum685.translatedRoot Elkies28.K28Z018.datum686.translatedRoot Elkies28.K28Z018.datum687.translatedRoot
    Elkies28.K28Z018.datum685.exponent Elkies28.K28Z018.datum686.exponent Elkies28.K28Z018.datum687.exponent
    Elkies28.K28Z018.datum685.root Elkies28.K28Z018.datum686.root Elkies28.K28Z018.datum687.root
    66102 66103 66104
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum685 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum685 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum685 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum686 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum686 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum686 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum687 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum687 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum687 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66104, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144661) =
      [(66102, 2), (66103, 2), (66104, 2)])

/-- Fully split scalar CSR row 144662, above 831529. -/
theorem row_144662 : ordinaryPi (FullData.A.row (144662 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 831529) := ⟨Elkies28.K28Z018.datum688.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144662 : Fin 149155) 831529
    Elkies28.K28Z018.datum688.translatedRoot Elkies28.K28Z018.datum689.translatedRoot Elkies28.K28Z018.datum690.translatedRoot
    Elkies28.K28Z018.datum688.exponent Elkies28.K28Z018.datum689.exponent Elkies28.K28Z018.datum690.exponent
    Elkies28.K28Z018.datum688.root Elkies28.K28Z018.datum689.root Elkies28.K28Z018.datum690.root
    66105 66106 66107
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum688 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum688 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum688 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum688 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum688 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum689 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum689 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum689 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum689 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum689 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum690 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum690 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum690 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum690 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum690 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66107, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144662) =
      [(66105, 2), (66106, 2), (66107, 2)])

/-- Fully split scalar CSR row 144663, above 831547. -/
theorem row_144663 : ordinaryPi (FullData.A.row (144663 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 831547) := ⟨Elkies28.K28Z018.datum692.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144663 : Fin 149155) 831547
    Elkies28.K28Z018.datum692.translatedRoot Elkies28.K28Z018.datum693.translatedRoot Elkies28.K28Z018.datum694.translatedRoot
    Elkies28.K28Z018.datum692.exponent Elkies28.K28Z018.datum693.exponent Elkies28.K28Z018.datum694.exponent
    Elkies28.K28Z018.datum692.root Elkies28.K28Z018.datum693.root Elkies28.K28Z018.datum694.root
    66109 66110 66111
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum692 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum692 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum692 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum693 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum693 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum693 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum694 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum694 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum694 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66111, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144663) =
      [(66109, 2), (66110, 2), (66111, 2)])

/-- Fully split scalar CSR row 144664, above 831697. -/
theorem row_144664 : ordinaryPi (FullData.A.row (144664 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 831697) := ⟨Elkies28.K28Z018.datum703.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144664 : Fin 149155) 831697
    Elkies28.K28Z018.datum703.translatedRoot Elkies28.K28Z018.datum704.translatedRoot Elkies28.K28Z018.datum705.translatedRoot
    Elkies28.K28Z018.datum703.exponent Elkies28.K28Z018.datum704.exponent Elkies28.K28Z018.datum705.exponent
    Elkies28.K28Z018.datum703.root Elkies28.K28Z018.datum704.root Elkies28.K28Z018.datum705.root
    66120 66121 66122
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum703 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum703 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum703 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum703 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum703 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum704 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum704 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum704 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum704 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum704 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum705 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum705 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum705 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum705 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum705 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66122, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144664) =
      [(66120, 2), (66121, 2), (66122, 2)])

/-- Fully split scalar CSR row 144665, above 831709. -/
theorem row_144665 : ordinaryPi (FullData.A.row (144665 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 831709) := ⟨Elkies28.K28Z018.datum707.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144665 : Fin 149155) 831709
    Elkies28.K28Z018.datum707.translatedRoot Elkies28.K28Z018.datum708.translatedRoot Elkies28.K28Z018.datum709.translatedRoot
    Elkies28.K28Z018.datum707.exponent Elkies28.K28Z018.datum708.exponent Elkies28.K28Z018.datum709.exponent
    Elkies28.K28Z018.datum707.root Elkies28.K28Z018.datum708.root Elkies28.K28Z018.datum709.root
    66124 66125 66126
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum707 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum707 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum707 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum707 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum707 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum708 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum708 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum708 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum708 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum708 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum709 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum709 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum709 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum709 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum709 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66126, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144665) =
      [(66124, 2), (66125, 2), (66126, 2)])

/-- Fully split scalar CSR row 144666, above 831713. -/
theorem row_144666 : ordinaryPi (FullData.A.row (144666 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 831713) := ⟨Elkies28.K28Z018.datum710.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144666 : Fin 149155) 831713
    Elkies28.K28Z018.datum710.translatedRoot Elkies28.K28Z018.datum711.translatedRoot Elkies28.K28Z018.datum712.translatedRoot
    Elkies28.K28Z018.datum710.exponent Elkies28.K28Z018.datum711.exponent Elkies28.K28Z018.datum712.exponent
    Elkies28.K28Z018.datum710.root Elkies28.K28Z018.datum711.root Elkies28.K28Z018.datum712.root
    66127 66128 66129
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum710 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum710 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum710 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum711 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum711 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum711 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum712 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum712 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum712 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66129, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144666) =
      [(66127, 2), (66128, 2), (66129, 2)])

/-- Fully split scalar CSR row 144667, above 831851. -/
theorem row_144667 : ordinaryPi (FullData.A.row (144667 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 831851) := ⟨Elkies28.K28Z018.datum718.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144667 : Fin 149155) 831851
    Elkies28.K28Z018.datum718.translatedRoot Elkies28.K28Z018.datum719.translatedRoot Elkies28.K28Z018.datum720.translatedRoot
    Elkies28.K28Z018.datum718.exponent Elkies28.K28Z018.datum719.exponent Elkies28.K28Z018.datum720.exponent
    Elkies28.K28Z018.datum718.root Elkies28.K28Z018.datum719.root Elkies28.K28Z018.datum720.root
    66135 66136 66137
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum718 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum718 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum718 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum718 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum718 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum719 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum719 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum719 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum719 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum719 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum720 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum720 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum720 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum720 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum720 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66137, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144667) =
      [(66135, 2), (66136, 2), (66137, 2)])

/-- Fully split scalar CSR row 144668, above 831913. -/
theorem row_144668 : ordinaryPi (FullData.A.row (144668 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 831913) := ⟨Elkies28.K28Z018.datum724.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144668 : Fin 149155) 831913
    Elkies28.K28Z018.datum724.translatedRoot Elkies28.K28Z018.datum725.translatedRoot Elkies28.K28Z018.datum726.translatedRoot
    Elkies28.K28Z018.datum724.exponent Elkies28.K28Z018.datum725.exponent Elkies28.K28Z018.datum726.exponent
    Elkies28.K28Z018.datum724.root Elkies28.K28Z018.datum725.root Elkies28.K28Z018.datum726.root
    66141 66142 66143
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum724 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum724 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum724 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum724 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum724 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum725 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum725 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum725 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum725 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum725 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum726 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum726 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum726 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum726 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum726 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66143, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144668) =
      [(66141, 2), (66142, 2), (66143, 2)])

/-- Fully split scalar CSR row 144669, above 831917. -/
theorem row_144669 : ordinaryPi (FullData.A.row (144669 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 831917) := ⟨Elkies28.K28Z018.datum727.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144669 : Fin 149155) 831917
    Elkies28.K28Z018.datum727.translatedRoot Elkies28.K28Z018.datum728.translatedRoot Elkies28.K28Z018.datum729.translatedRoot
    Elkies28.K28Z018.datum727.exponent Elkies28.K28Z018.datum728.exponent Elkies28.K28Z018.datum729.exponent
    Elkies28.K28Z018.datum727.root Elkies28.K28Z018.datum728.root Elkies28.K28Z018.datum729.root
    66144 66145 66146
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum727 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum727 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum727 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum727 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum727 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum728 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum728 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum728 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum728 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum728 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum729 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum729 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum729 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum729 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum729 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66146, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144669) =
      [(66144, 2), (66145, 2), (66146, 2)])

/-- Fully split scalar CSR row 144670, above 832063. -/
theorem row_144670 : ordinaryPi (FullData.A.row (144670 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 832063) := ⟨Elkies28.K28Z018.datum732.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144670 : Fin 149155) 832063
    Elkies28.K28Z018.datum732.translatedRoot Elkies28.K28Z018.datum733.translatedRoot Elkies28.K28Z018.datum734.translatedRoot
    Elkies28.K28Z018.datum732.exponent Elkies28.K28Z018.datum733.exponent Elkies28.K28Z018.datum734.exponent
    Elkies28.K28Z018.datum732.root Elkies28.K28Z018.datum733.root Elkies28.K28Z018.datum734.root
    66149 66150 66151
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum732 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum732 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum732 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum732 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum732 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum733 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum733 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum733 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum733 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum733 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum734 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum734 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum734 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum734 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum734 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66151, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144670) =
      [(66149, 2), (66150, 2), (66151, 2)])

/-- Fully split scalar CSR row 144671, above 832159. -/
theorem row_144671 : ordinaryPi (FullData.A.row (144671 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 832159) := ⟨Elkies28.K28Z018.datum742.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144671 : Fin 149155) 832159
    Elkies28.K28Z018.datum742.translatedRoot Elkies28.K28Z018.datum743.translatedRoot Elkies28.K28Z018.datum744.translatedRoot
    Elkies28.K28Z018.datum742.exponent Elkies28.K28Z018.datum743.exponent Elkies28.K28Z018.datum744.exponent
    Elkies28.K28Z018.datum742.root Elkies28.K28Z018.datum743.root Elkies28.K28Z018.datum744.root
    66159 66160 66161
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum742 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum742 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum742 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum742 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum742 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66159, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum743 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum743 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum743 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum743 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum743 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum744 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum744 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum744 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum744 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum744 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66161, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144671) =
      [(66159, 2), (66160, 2), (66161, 2)])

/-- Fully split scalar CSR row 144672, above 832211. -/
theorem row_144672 : ordinaryPi (FullData.A.row (144672 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 832211) := ⟨Elkies28.K28Z018.datum745.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144672 : Fin 149155) 832211
    Elkies28.K28Z018.datum745.translatedRoot Elkies28.K28Z018.datum746.translatedRoot Elkies28.K28Z018.datum747.translatedRoot
    Elkies28.K28Z018.datum745.exponent Elkies28.K28Z018.datum746.exponent Elkies28.K28Z018.datum747.exponent
    Elkies28.K28Z018.datum745.root Elkies28.K28Z018.datum746.root Elkies28.K28Z018.datum747.root
    66162 66163 66164
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum745 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum745 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum745 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum745 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum745 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum746 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum746 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum746 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum747 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum747 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum747 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66164, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144672) =
      [(66162, 2), (66163, 2), (66164, 2)])

/-- Fully split scalar CSR row 144673, above 832327. -/
theorem row_144673 : ordinaryPi (FullData.A.row (144673 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 832327) := ⟨Elkies28.K28Z018.datum751.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144673 : Fin 149155) 832327
    Elkies28.K28Z018.datum751.translatedRoot Elkies28.K28Z018.datum752.translatedRoot Elkies28.K28Z018.datum753.translatedRoot
    Elkies28.K28Z018.datum751.exponent Elkies28.K28Z018.datum752.exponent Elkies28.K28Z018.datum753.exponent
    Elkies28.K28Z018.datum751.root Elkies28.K28Z018.datum752.root Elkies28.K28Z018.datum753.root
    66168 66169 66170
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum751 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum751 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum751 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum751 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum751 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum752 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum752 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum752 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum752 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum752 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum753 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum753 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum753 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum753 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum753 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66170, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144673) =
      [(66168, 2), (66169, 2), (66170, 2)])

/-- Fully split scalar CSR row 144674, above 832367. -/
theorem row_144674 : ordinaryPi (FullData.A.row (144674 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 832367) := ⟨Elkies28.K28Z018.datum757.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144674 : Fin 149155) 832367
    Elkies28.K28Z018.datum757.translatedRoot Elkies28.K28Z018.datum758.translatedRoot Elkies28.K28Z018.datum759.translatedRoot
    Elkies28.K28Z018.datum757.exponent Elkies28.K28Z018.datum758.exponent Elkies28.K28Z018.datum759.exponent
    Elkies28.K28Z018.datum757.root Elkies28.K28Z018.datum758.root Elkies28.K28Z018.datum759.root
    66174 66175 66176
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum757 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum757 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum757 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum757 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum757 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum758 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum758 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum758 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum758 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum758 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum759 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum759 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum759 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum759 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum759 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66176, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144674) =
      [(66174, 2), (66175, 2), (66176, 2)])

/-- Fully split scalar CSR row 144675, above 832373. -/
theorem row_144675 : ordinaryPi (FullData.A.row (144675 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 832373) := ⟨Elkies28.K28Z018.datum761.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144675 : Fin 149155) 832373
    Elkies28.K28Z018.datum761.translatedRoot Elkies28.K28Z018.datum762.translatedRoot Elkies28.K28Z018.datum763.translatedRoot
    Elkies28.K28Z018.datum761.exponent Elkies28.K28Z018.datum762.exponent Elkies28.K28Z018.datum763.exponent
    Elkies28.K28Z018.datum761.root Elkies28.K28Z018.datum762.root Elkies28.K28Z018.datum763.root
    66178 66179 66180
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum761 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum761 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum761 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum762 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum762 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum762 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum762 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum762 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum763 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum763 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum763 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66180, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144675) =
      [(66178, 2), (66179, 2), (66180, 2)])

/-- Fully split scalar CSR row 144676, above 832399. -/
theorem row_144676 : ordinaryPi (FullData.A.row (144676 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 832399) := ⟨Elkies28.K28Z018.datum765.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144676 : Fin 149155) 832399
    Elkies28.K28Z018.datum765.translatedRoot Elkies28.K28Z018.datum766.translatedRoot Elkies28.K28Z018.datum767.translatedRoot
    Elkies28.K28Z018.datum765.exponent Elkies28.K28Z018.datum766.exponent Elkies28.K28Z018.datum767.exponent
    Elkies28.K28Z018.datum765.root Elkies28.K28Z018.datum766.root Elkies28.K28Z018.datum767.root
    66182 66183 66184
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum765 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum765 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum765 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum765 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum765 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66182, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum766 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum766 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum766 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum766 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum766 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum767 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum767 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum767 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum767 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum767 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66184, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144676) =
      [(66182, 2), (66183, 2), (66184, 2)])

/-- Fully split scalar CSR row 144677, above 832477. -/
theorem row_144677 : ordinaryPi (FullData.A.row (144677 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 832477) := ⟨Elkies28.K28Z018.datum770.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144677 : Fin 149155) 832477
    Elkies28.K28Z018.datum770.translatedRoot Elkies28.K28Z018.datum771.translatedRoot Elkies28.K28Z018.datum772.translatedRoot
    Elkies28.K28Z018.datum770.exponent Elkies28.K28Z018.datum771.exponent Elkies28.K28Z018.datum772.exponent
    Elkies28.K28Z018.datum770.root Elkies28.K28Z018.datum771.root Elkies28.K28Z018.datum772.root
    66187 66188 66189
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum770 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum770 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum770 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum770 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum770 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum771 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum771 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum771 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum771 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum771 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum772 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum772 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum772 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum772 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum772 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66189, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144677) =
      [(66187, 2), (66188, 2), (66189, 2)])

/-- Fully split scalar CSR row 144678, above 832487. -/
theorem row_144678 : ordinaryPi (FullData.A.row (144678 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 832487) := ⟨Elkies28.K28Z018.datum774.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144678 : Fin 149155) 832487
    Elkies28.K28Z018.datum774.translatedRoot Elkies28.K28Z018.datum775.translatedRoot Elkies28.K28Z018.datum776.translatedRoot
    Elkies28.K28Z018.datum774.exponent Elkies28.K28Z018.datum775.exponent Elkies28.K28Z018.datum776.exponent
    Elkies28.K28Z018.datum774.root Elkies28.K28Z018.datum775.root Elkies28.K28Z018.datum776.root
    66191 66192 66193
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum774 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum774 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum774 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum775 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum775 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum775 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum775 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum775 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum776 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum776 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum776 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum776 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum776 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66193, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144678) =
      [(66191, 2), (66192, 2), (66193, 2)])

/-- Fully split scalar CSR row 144679, above 832493. -/
theorem row_144679 : ordinaryPi (FullData.A.row (144679 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 832493) := ⟨Elkies28.K28Z018.datum777.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144679 : Fin 149155) 832493
    Elkies28.K28Z018.datum777.translatedRoot Elkies28.K28Z018.datum778.translatedRoot Elkies28.K28Z018.datum779.translatedRoot
    Elkies28.K28Z018.datum777.exponent Elkies28.K28Z018.datum778.exponent Elkies28.K28Z018.datum779.exponent
    Elkies28.K28Z018.datum777.root Elkies28.K28Z018.datum778.root Elkies28.K28Z018.datum779.root
    66194 66195 66196
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum777 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum777 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum777 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum777 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum777 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum778 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum778 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum778 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum779 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum779 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum779 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66196, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144679) =
      [(66194, 2), (66195, 2), (66196, 2)])

/-- Fully split scalar CSR row 144680, above 832519. -/
theorem row_144680 : ordinaryPi (FullData.A.row (144680 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 832519) := ⟨Elkies28.K28Z018.datum781.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144680 : Fin 149155) 832519
    Elkies28.K28Z018.datum781.translatedRoot Elkies28.K28Z018.datum782.translatedRoot Elkies28.K28Z018.datum783.translatedRoot
    Elkies28.K28Z018.datum781.exponent Elkies28.K28Z018.datum782.exponent Elkies28.K28Z018.datum783.exponent
    Elkies28.K28Z018.datum781.root Elkies28.K28Z018.datum782.root Elkies28.K28Z018.datum783.root
    66198 66199 66200
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum781 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum781 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum781 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum782 ∈ Elkies28.K28C330.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum782 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum782 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum782 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum782 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum783 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum783 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum783 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum783 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum783 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66200, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144680) =
      [(66198, 2), (66199, 2), (66200, 2)])

/-- Fully split scalar CSR row 144681, above 832583. -/
theorem row_144681 : ordinaryPi (FullData.A.row (144681 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 832583) := ⟨Elkies28.K28Z018.datum784.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144681 : Fin 149155) 832583
    Elkies28.K28Z018.datum784.translatedRoot Elkies28.K28Z018.datum785.translatedRoot Elkies28.K28Z018.datum786.translatedRoot
    Elkies28.K28Z018.datum784.exponent Elkies28.K28Z018.datum785.exponent Elkies28.K28Z018.datum786.exponent
    Elkies28.K28Z018.datum784.root Elkies28.K28Z018.datum785.root Elkies28.K28Z018.datum786.root
    66201 66202 66203
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum784 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum784 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum784 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum784 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum784 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66201, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum785 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum785 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum785 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum785 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum785 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum786 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum786 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum786 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum786 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum786 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66203, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144681) =
      [(66201, 2), (66202, 2), (66203, 2)])

/-- Fully split scalar CSR row 144682, above 832627. -/
theorem row_144682 : ordinaryPi (FullData.A.row (144682 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 832627) := ⟨Elkies28.K28Z018.datum788.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144682 : Fin 149155) 832627
    Elkies28.K28Z018.datum788.translatedRoot Elkies28.K28Z018.datum789.translatedRoot Elkies28.K28Z018.datum790.translatedRoot
    Elkies28.K28Z018.datum788.exponent Elkies28.K28Z018.datum789.exponent Elkies28.K28Z018.datum790.exponent
    Elkies28.K28Z018.datum788.root Elkies28.K28Z018.datum789.root Elkies28.K28Z018.datum790.root
    66205 66206 66207
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum788 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum788 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum788 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum788 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum788 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum789 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum789 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum789 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum790 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum790 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum790 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum790 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum790 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66207, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144682) =
      [(66205, 2), (66206, 2), (66207, 2)])

/-- Fully split scalar CSR row 144683, above 832639. -/
theorem row_144683 : ordinaryPi (FullData.A.row (144683 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 832639) := ⟨Elkies28.K28Z018.datum792.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144683 : Fin 149155) 832639
    Elkies28.K28Z018.datum792.translatedRoot Elkies28.K28Z018.datum793.translatedRoot Elkies28.K28Z018.datum794.translatedRoot
    Elkies28.K28Z018.datum792.exponent Elkies28.K28Z018.datum793.exponent Elkies28.K28Z018.datum794.exponent
    Elkies28.K28Z018.datum792.root Elkies28.K28Z018.datum793.root Elkies28.K28Z018.datum794.root
    66209 66210 66211
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum792 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum792 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum792 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum793 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum793 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum793 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum794 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum794 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum794 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum794 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum794 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66211, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144683) =
      [(66209, 2), (66210, 2), (66211, 2)])

/-- Fully split scalar CSR row 144684, above 832679. -/
theorem row_144684 : ordinaryPi (FullData.A.row (144684 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 832679) := ⟨Elkies28.K28Z018.datum795.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144684 : Fin 149155) 832679
    Elkies28.K28Z018.datum795.translatedRoot Elkies28.K28Z018.datum796.translatedRoot Elkies28.K28Z018.datum797.translatedRoot
    Elkies28.K28Z018.datum795.exponent Elkies28.K28Z018.datum796.exponent Elkies28.K28Z018.datum797.exponent
    Elkies28.K28Z018.datum795.root Elkies28.K28Z018.datum796.root Elkies28.K28Z018.datum797.root
    66212 66213 66214
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum795 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum795 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum795 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum795 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum795 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66212, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum796 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum796 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum796 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum797 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum797 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum797 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66214, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144684) =
      [(66212, 2), (66213, 2), (66214, 2)])

/-- Fully split scalar CSR row 144685, above 832703. -/
theorem row_144685 : ordinaryPi (FullData.A.row (144685 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 832703) := ⟨Elkies28.K28Z018.datum799.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144685 : Fin 149155) 832703
    Elkies28.K28Z018.datum799.translatedRoot Elkies28.K28Z018.datum800.translatedRoot Elkies28.K28Z018.datum801.translatedRoot
    Elkies28.K28Z018.datum799.exponent Elkies28.K28Z018.datum800.exponent Elkies28.K28Z018.datum801.exponent
    Elkies28.K28Z018.datum799.root Elkies28.K28Z018.datum800.root Elkies28.K28Z018.datum801.root
    66216 66217 66218
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum799 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum799 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum799 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum799 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum799 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum800 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum800 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum800 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum800 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum800 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum801 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum801 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum801 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum801 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum801 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66218, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144685) =
      [(66216, 2), (66217, 2), (66218, 2)])

/-- Fully split scalar CSR row 144686, above 832757. -/
theorem row_144686 : ordinaryPi (FullData.A.row (144686 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 832757) := ⟨Elkies28.K28Z018.datum803.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144686 : Fin 149155) 832757
    Elkies28.K28Z018.datum803.translatedRoot Elkies28.K28Z018.datum804.translatedRoot Elkies28.K28Z018.datum805.translatedRoot
    Elkies28.K28Z018.datum803.exponent Elkies28.K28Z018.datum804.exponent Elkies28.K28Z018.datum805.exponent
    Elkies28.K28Z018.datum803.root Elkies28.K28Z018.datum804.root Elkies28.K28Z018.datum805.root
    66220 66221 66222
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum803 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum803 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum803 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum803 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum803 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum804 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum804 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum804 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum805 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum805 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum805 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66222, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144686) =
      [(66220, 2), (66221, 2), (66222, 2)])

/-- Fully split scalar CSR row 144687, above 832763. -/
theorem row_144687 : ordinaryPi (FullData.A.row (144687 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 832763) := ⟨Elkies28.K28Z018.datum806.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144687 : Fin 149155) 832763
    Elkies28.K28Z018.datum806.translatedRoot Elkies28.K28Z018.datum807.translatedRoot Elkies28.K28Z018.datum808.translatedRoot
    Elkies28.K28Z018.datum806.exponent Elkies28.K28Z018.datum807.exponent Elkies28.K28Z018.datum808.exponent
    Elkies28.K28Z018.datum806.root Elkies28.K28Z018.datum807.root Elkies28.K28Z018.datum808.root
    66223 66224 66225
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum806 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum806 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum806 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum806 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum806 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum807 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum807 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum807 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum807 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum807 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum808 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum808 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum808 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum808 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum808 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66225, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144687) =
      [(66223, 2), (66224, 2), (66225, 2)])

/-- Fully split scalar CSR row 144688, above 832879. -/
theorem row_144688 : ordinaryPi (FullData.A.row (144688 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 832879) := ⟨Elkies28.K28Z018.datum813.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144688 : Fin 149155) 832879
    Elkies28.K28Z018.datum813.translatedRoot Elkies28.K28Z018.datum814.translatedRoot Elkies28.K28Z018.datum815.translatedRoot
    Elkies28.K28Z018.datum813.exponent Elkies28.K28Z018.datum814.exponent Elkies28.K28Z018.datum815.exponent
    Elkies28.K28Z018.datum813.root Elkies28.K28Z018.datum814.root Elkies28.K28Z018.datum815.root
    66230 66231 66232
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum813 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum813 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum813 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum813 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum813 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum814 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum814 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum814 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum814 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum814 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum815 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum815 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum815 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum815 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum815 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66232, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144688) =
      [(66230, 2), (66231, 2), (66232, 2)])

/-- Fully split scalar CSR row 144689, above 833429. -/
theorem row_144689 : ordinaryPi (FullData.A.row (144689 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 833429) := ⟨Elkies28.K28Z018.datum836.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144689 : Fin 149155) 833429
    Elkies28.K28Z018.datum836.translatedRoot Elkies28.K28Z018.datum837.translatedRoot Elkies28.K28Z018.datum838.translatedRoot
    Elkies28.K28Z018.datum836.exponent Elkies28.K28Z018.datum837.exponent Elkies28.K28Z018.datum838.exponent
    Elkies28.K28Z018.datum836.root Elkies28.K28Z018.datum837.root Elkies28.K28Z018.datum838.root
    66253 66254 66255
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum836 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum836 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum836 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum837 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum837 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum837 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum837 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum837 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum838 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum838 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum838 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66255, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144689) =
      [(66253, 2), (66254, 2), (66255, 2)])

/-- Fully split scalar CSR row 144690, above 833717. -/
theorem row_144690 : ordinaryPi (FullData.A.row (144690 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 833717) := ⟨Elkies28.K28Z018.datum848.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144690 : Fin 149155) 833717
    Elkies28.K28Z018.datum848.translatedRoot Elkies28.K28Z018.datum849.translatedRoot Elkies28.K28Z018.datum850.translatedRoot
    Elkies28.K28Z018.datum848.exponent Elkies28.K28Z018.datum849.exponent Elkies28.K28Z018.datum850.exponent
    Elkies28.K28Z018.datum848.root Elkies28.K28Z018.datum849.root Elkies28.K28Z018.datum850.root
    66265 66266 66267
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum848 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum848 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum848 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum849 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum849 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum849 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum850 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum850 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum850 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum850 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum850 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66267, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144690) =
      [(66265, 2), (66266, 2), (66267, 2)])

/-- Fully split scalar CSR row 144691, above 833843. -/
theorem row_144691 : ordinaryPi (FullData.A.row (144691 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 833843) := ⟨Elkies28.K28Z018.datum855.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144691 : Fin 149155) 833843
    Elkies28.K28Z018.datum855.translatedRoot Elkies28.K28Z018.datum856.translatedRoot Elkies28.K28Z018.datum857.translatedRoot
    Elkies28.K28Z018.datum855.exponent Elkies28.K28Z018.datum856.exponent Elkies28.K28Z018.datum857.exponent
    Elkies28.K28Z018.datum855.root Elkies28.K28Z018.datum856.root Elkies28.K28Z018.datum857.root
    66272 66273 66274
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum855 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum855 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum855 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum855 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum855 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum856 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum856 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum856 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum857 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum857 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum857 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66274, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144691) =
      [(66272, 2), (66273, 2), (66274, 2)])

/-- Fully split scalar CSR row 144692, above 834007. -/
theorem row_144692 : ordinaryPi (FullData.A.row (144692 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 834007) := ⟨Elkies28.K28Z018.datum865.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144692 : Fin 149155) 834007
    Elkies28.K28Z018.datum865.translatedRoot Elkies28.K28Z018.datum866.translatedRoot Elkies28.K28Z018.datum867.translatedRoot
    Elkies28.K28Z018.datum865.exponent Elkies28.K28Z018.datum866.exponent Elkies28.K28Z018.datum867.exponent
    Elkies28.K28Z018.datum865.root Elkies28.K28Z018.datum866.root Elkies28.K28Z018.datum867.root
    66282 66283 66284
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum865 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum865 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum865 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum865 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum865 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum866 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum866 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum866 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum866 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum866 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum867 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum867 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum867 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum867 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum867 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66284, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144692) =
      [(66282, 2), (66283, 2), (66284, 2)])

/-- Fully split scalar CSR row 144693, above 834131. -/
theorem row_144693 : ordinaryPi (FullData.A.row (144693 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 834131) := ⟨Elkies28.K28Z018.datum871.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144693 : Fin 149155) 834131
    Elkies28.K28Z018.datum871.translatedRoot Elkies28.K28Z018.datum872.translatedRoot Elkies28.K28Z018.datum873.translatedRoot
    Elkies28.K28Z018.datum871.exponent Elkies28.K28Z018.datum872.exponent Elkies28.K28Z018.datum873.exponent
    Elkies28.K28Z018.datum871.root Elkies28.K28Z018.datum872.root Elkies28.K28Z018.datum873.root
    66288 66289 66290
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum871 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum871 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum871 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum872 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum872 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum872 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum873 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum873 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum873 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum873 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum873 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66290, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144693) =
      [(66288, 2), (66289, 2), (66290, 2)])

/-- Fully split scalar CSR row 144694, above 834221. -/
theorem row_144694 : ordinaryPi (FullData.A.row (144694 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 834221) := ⟨Elkies28.K28Z018.datum877.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144694 : Fin 149155) 834221
    Elkies28.K28Z018.datum877.translatedRoot Elkies28.K28Z018.datum878.translatedRoot Elkies28.K28Z018.datum879.translatedRoot
    Elkies28.K28Z018.datum877.exponent Elkies28.K28Z018.datum878.exponent Elkies28.K28Z018.datum879.exponent
    Elkies28.K28Z018.datum877.root Elkies28.K28Z018.datum878.root Elkies28.K28Z018.datum879.root
    66294 66295 66296
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum877 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum877 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum877 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum877 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum877 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum878 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum878 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum878 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum878 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum878 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66295, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum879 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum879 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum879 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum879 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum879 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66296, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144694) =
      [(66294, 2), (66295, 2), (66296, 2)])

/-- Fully split scalar CSR row 144695, above 834259. -/
theorem row_144695 : ordinaryPi (FullData.A.row (144695 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 834259) := ⟨Elkies28.K28Z018.datum881.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144695 : Fin 149155) 834259
    Elkies28.K28Z018.datum881.translatedRoot Elkies28.K28Z018.datum882.translatedRoot Elkies28.K28Z018.datum883.translatedRoot
    Elkies28.K28Z018.datum881.exponent Elkies28.K28Z018.datum882.exponent Elkies28.K28Z018.datum883.exponent
    Elkies28.K28Z018.datum881.root Elkies28.K28Z018.datum882.root Elkies28.K28Z018.datum883.root
    66298 66299 66300
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum881 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum881 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum881 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum881 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum881 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum882 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum882 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum882 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum882 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum882 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66299, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum883 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum883 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum883 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum883 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum883 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66300, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144695) =
      [(66298, 2), (66299, 2), (66300, 2)])

/-- Fully split scalar CSR row 144696, above 834269. -/
theorem row_144696 : ordinaryPi (FullData.A.row (144696 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 834269) := ⟨Elkies28.K28Z018.datum884.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144696 : Fin 149155) 834269
    Elkies28.K28Z018.datum884.translatedRoot Elkies28.K28Z018.datum885.translatedRoot Elkies28.K28Z018.datum886.translatedRoot
    Elkies28.K28Z018.datum884.exponent Elkies28.K28Z018.datum885.exponent Elkies28.K28Z018.datum886.exponent
    Elkies28.K28Z018.datum884.root Elkies28.K28Z018.datum885.root Elkies28.K28Z018.datum886.root
    66301 66302 66303
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum884 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum884 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum884 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum884 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum884 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum885 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum885 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum885 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum886 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum886 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum886 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum886 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum886 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66303, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144696) =
      [(66301, 2), (66302, 2), (66303, 2)])

/-- Fully split scalar CSR row 144697, above 834311. -/
theorem row_144697 : ordinaryPi (FullData.A.row (144697 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 834311) := ⟨Elkies28.K28Z018.datum891.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144697 : Fin 149155) 834311
    Elkies28.K28Z018.datum891.translatedRoot Elkies28.K28Z018.datum892.translatedRoot Elkies28.K28Z018.datum893.translatedRoot
    Elkies28.K28Z018.datum891.exponent Elkies28.K28Z018.datum892.exponent Elkies28.K28Z018.datum893.exponent
    Elkies28.K28Z018.datum891.root Elkies28.K28Z018.datum892.root Elkies28.K28Z018.datum893.root
    66308 66309 66310
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum891 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum891 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum891 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum891 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum891 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum892 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum892 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum892 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum892 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum892 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum893 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum893 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum893 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66310, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144697) =
      [(66308, 2), (66309, 2), (66310, 2)])

/-- Fully split scalar CSR row 144698, above 834439. -/
theorem row_144698 : ordinaryPi (FullData.A.row (144698 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 834439) := ⟨Elkies28.K28Z018.datum897.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144698 : Fin 149155) 834439
    Elkies28.K28Z018.datum897.translatedRoot Elkies28.K28Z018.datum898.translatedRoot Elkies28.K28Z018.datum899.translatedRoot
    Elkies28.K28Z018.datum897.exponent Elkies28.K28Z018.datum898.exponent Elkies28.K28Z018.datum899.exponent
    Elkies28.K28Z018.datum897.root Elkies28.K28Z018.datum898.root Elkies28.K28Z018.datum899.root
    66314 66315 66316
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum897 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum897 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum897 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum898 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum898 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum898 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum898 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum898 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum899 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum899 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum899 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66316, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144698) =
      [(66314, 2), (66315, 2), (66316, 2)])

/-- Fully split scalar CSR row 144699, above 834593. -/
theorem row_144699 : ordinaryPi (FullData.A.row (144699 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 834593) := ⟨Elkies28.K28Z018.datum906.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144699 : Fin 149155) 834593
    Elkies28.K28Z018.datum906.translatedRoot Elkies28.K28Z018.datum907.translatedRoot Elkies28.K28Z018.datum908.translatedRoot
    Elkies28.K28Z018.datum906.exponent Elkies28.K28Z018.datum907.exponent Elkies28.K28Z018.datum908.exponent
    Elkies28.K28Z018.datum906.root Elkies28.K28Z018.datum907.root Elkies28.K28Z018.datum908.root
    66323 66324 66325
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum906 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum906 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum906 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66323, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum907 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum907 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum907 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum907 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum907 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66324, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum908 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum908 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum908 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum908 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum908 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66325, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144699) =
      [(66323, 2), (66324, 2), (66325, 2)])

/-- Fully split scalar CSR row 144700, above 834629. -/
theorem row_144700 : ordinaryPi (FullData.A.row (144700 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 834629) := ⟨Elkies28.K28Z018.datum913.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144700 : Fin 149155) 834629
    Elkies28.K28Z018.datum913.translatedRoot Elkies28.K28Z018.datum914.translatedRoot Elkies28.K28Z018.datum915.translatedRoot
    Elkies28.K28Z018.datum913.exponent Elkies28.K28Z018.datum914.exponent Elkies28.K28Z018.datum915.exponent
    Elkies28.K28Z018.datum913.root Elkies28.K28Z018.datum914.root Elkies28.K28Z018.datum915.root
    66330 66331 66332
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum913 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum913 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum913 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum913 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum913 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum914 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum914 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum914 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum914 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum914 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum915 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum915 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum915 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66332, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144700) =
      [(66330, 2), (66331, 2), (66332, 2)])

/-- Fully split scalar CSR row 144701, above 834787. -/
theorem row_144701 : ordinaryPi (FullData.A.row (144701 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 834787) := ⟨Elkies28.K28Z018.datum924.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144701 : Fin 149155) 834787
    Elkies28.K28Z018.datum924.translatedRoot Elkies28.K28Z018.datum925.translatedRoot Elkies28.K28Z018.datum926.translatedRoot
    Elkies28.K28Z018.datum924.exponent Elkies28.K28Z018.datum925.exponent Elkies28.K28Z018.datum926.exponent
    Elkies28.K28Z018.datum924.root Elkies28.K28Z018.datum925.root Elkies28.K28Z018.datum926.root
    66341 66342 66343
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum924 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum924 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum924 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum925 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum925 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum925 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum926 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum926 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum926 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum926 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum926 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66343, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144701) =
      [(66341, 2), (66342, 2), (66343, 2)])

/-- Fully split scalar CSR row 144702, above 834797. -/
theorem row_144702 : ordinaryPi (FullData.A.row (144702 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 834797) := ⟨Elkies28.K28Z018.datum927.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144702 : Fin 149155) 834797
    Elkies28.K28Z018.datum927.translatedRoot Elkies28.K28Z018.datum928.translatedRoot Elkies28.K28Z018.datum929.translatedRoot
    Elkies28.K28Z018.datum927.exponent Elkies28.K28Z018.datum928.exponent Elkies28.K28Z018.datum929.exponent
    Elkies28.K28Z018.datum927.root Elkies28.K28Z018.datum928.root Elkies28.K28Z018.datum929.root
    66344 66345 66346
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum927 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum927 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum927 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum927 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum927 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66344, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum928 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum928 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum928 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum928 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum928 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum929 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum929 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum929 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66346, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144702) =
      [(66344, 2), (66345, 2), (66346, 2)])

/-- Fully split scalar CSR row 144703, above 834811. -/
theorem row_144703 : ordinaryPi (FullData.A.row (144703 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 834811) := ⟨Elkies28.K28Z018.datum930.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144703 : Fin 149155) 834811
    Elkies28.K28Z018.datum930.translatedRoot Elkies28.K28Z018.datum931.translatedRoot Elkies28.K28Z018.datum932.translatedRoot
    Elkies28.K28Z018.datum930.exponent Elkies28.K28Z018.datum931.exponent Elkies28.K28Z018.datum932.exponent
    Elkies28.K28Z018.datum930.root Elkies28.K28Z018.datum931.root Elkies28.K28Z018.datum932.root
    66347 66348 66349
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum930 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum930 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum930 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum931 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum931 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum931 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum932 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum932 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum932 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum932 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum932 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66349, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144703) =
      [(66347, 2), (66348, 2), (66349, 2)])

/-- Fully split scalar CSR row 144704, above 834829. -/
theorem row_144704 : ordinaryPi (FullData.A.row (144704 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 834829) := ⟨Elkies28.K28Z018.datum933.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144704 : Fin 149155) 834829
    Elkies28.K28Z018.datum933.translatedRoot Elkies28.K28Z018.datum934.translatedRoot Elkies28.K28Z018.datum935.translatedRoot
    Elkies28.K28Z018.datum933.exponent Elkies28.K28Z018.datum934.exponent Elkies28.K28Z018.datum935.exponent
    Elkies28.K28Z018.datum933.root Elkies28.K28Z018.datum934.root Elkies28.K28Z018.datum935.root
    66350 66351 66352
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum933 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum933 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum933 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum933 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum933 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum934 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum934 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum934 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum934 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum934 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum935 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum935 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum935 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum935 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum935 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66352, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144704) =
      [(66350, 2), (66351, 2), (66352, 2)])

/-- Fully split scalar CSR row 144705, above 834913. -/
theorem row_144705 : ordinaryPi (FullData.A.row (144705 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 834913) := ⟨Elkies28.K28Z018.datum938.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144705 : Fin 149155) 834913
    Elkies28.K28Z018.datum938.translatedRoot Elkies28.K28Z018.datum939.translatedRoot Elkies28.K28Z018.datum940.translatedRoot
    Elkies28.K28Z018.datum938.exponent Elkies28.K28Z018.datum939.exponent Elkies28.K28Z018.datum940.exponent
    Elkies28.K28Z018.datum938.root Elkies28.K28Z018.datum939.root Elkies28.K28Z018.datum940.root
    66355 66356 66357
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum938 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum938 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum938 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum938 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum938 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum939 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum939 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum939 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum939 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum939 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum940 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum940 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum940 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66357, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144705) =
      [(66355, 2), (66356, 2), (66357, 2)])

/-- Fully split scalar CSR row 144706, above 834949. -/
theorem row_144706 : ordinaryPi (FullData.A.row (144706 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 834949) := ⟨Elkies28.K28Z018.datum943.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144706 : Fin 149155) 834949
    Elkies28.K28Z018.datum943.translatedRoot Elkies28.K28Z018.datum944.translatedRoot Elkies28.K28Z018.datum945.translatedRoot
    Elkies28.K28Z018.datum943.exponent Elkies28.K28Z018.datum944.exponent Elkies28.K28Z018.datum945.exponent
    Elkies28.K28Z018.datum943.root Elkies28.K28Z018.datum944.root Elkies28.K28Z018.datum945.root
    66360 66361 66362
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum943 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum943 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum943 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum944 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum944 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum944 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum944 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum944 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum945 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum945 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum945 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum945 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum945 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66362, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144706) =
      [(66360, 2), (66361, 2), (66362, 2)])

/-- Fully split scalar CSR row 144707, above 835033. -/
theorem row_144707 : ordinaryPi (FullData.A.row (144707 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 835033) := ⟨Elkies28.K28Z018.datum951.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144707 : Fin 149155) 835033
    Elkies28.K28Z018.datum951.translatedRoot Elkies28.K28Z018.datum952.translatedRoot Elkies28.K28Z018.datum953.translatedRoot
    Elkies28.K28Z018.datum951.exponent Elkies28.K28Z018.datum952.exponent Elkies28.K28Z018.datum953.exponent
    Elkies28.K28Z018.datum951.root Elkies28.K28Z018.datum952.root Elkies28.K28Z018.datum953.root
    66368 66369 66370
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum951 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum951 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum951 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum951 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum951 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum952 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum952 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum952 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum953 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum953 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum953 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66370, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144707) =
      [(66368, 2), (66369, 2), (66370, 2)])

/-- Fully split scalar CSR row 144708, above 835441. -/
theorem row_144708 : ordinaryPi (FullData.A.row (144708 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 835441) := ⟨Elkies28.K28Z018.datum972.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144708 : Fin 149155) 835441
    Elkies28.K28Z018.datum972.translatedRoot Elkies28.K28Z018.datum973.translatedRoot Elkies28.K28Z018.datum974.translatedRoot
    Elkies28.K28Z018.datum972.exponent Elkies28.K28Z018.datum973.exponent Elkies28.K28Z018.datum974.exponent
    Elkies28.K28Z018.datum972.root Elkies28.K28Z018.datum973.root Elkies28.K28Z018.datum974.root
    66389 66390 66391
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum972 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum972 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum972 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum972 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum972 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum973 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum973 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum973 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum973 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum973 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum974 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum974 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum974 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum974 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum974 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66391, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144708) =
      [(66389, 2), (66390, 2), (66391, 2)])

/-- Fully split scalar CSR row 144709, above 835559. -/
theorem row_144709 : ordinaryPi (FullData.A.row (144709 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 835559) := ⟨Elkies28.K28Z018.datum978.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144709 : Fin 149155) 835559
    Elkies28.K28Z018.datum978.translatedRoot Elkies28.K28Z018.datum979.translatedRoot Elkies28.K28Z018.datum980.translatedRoot
    Elkies28.K28Z018.datum978.exponent Elkies28.K28Z018.datum979.exponent Elkies28.K28Z018.datum980.exponent
    Elkies28.K28Z018.datum978.root Elkies28.K28Z018.datum979.root Elkies28.K28Z018.datum980.root
    66395 66396 66397
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum978 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum978 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum978 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum979 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum979 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum979 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum980 ∈ Elkies28.K28C331.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum980 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum980 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum980 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum980 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66397, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144709) =
      [(66395, 2), (66396, 2), (66397, 2)])

/-- Fully split scalar CSR row 144710, above 835633. -/
theorem row_144710 : ordinaryPi (FullData.A.row (144710 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 835633) := ⟨Elkies28.K28Z018.datum984.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144710 : Fin 149155) 835633
    Elkies28.K28Z018.datum984.translatedRoot Elkies28.K28Z018.datum985.translatedRoot Elkies28.K28Z018.datum986.translatedRoot
    Elkies28.K28Z018.datum984.exponent Elkies28.K28Z018.datum985.exponent Elkies28.K28Z018.datum986.exponent
    Elkies28.K28Z018.datum984.root Elkies28.K28Z018.datum985.root Elkies28.K28Z018.datum986.root
    66401 66402 66403
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum984 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum984 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum984 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum984 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum984 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum985 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum985 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum985 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum985 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum985 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum986 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum986 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum986 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66403, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144710) =
      [(66401, 2), (66402, 2), (66403, 2)])

/-- Fully split scalar CSR row 144711, above 835717. -/
theorem row_144711 : ordinaryPi (FullData.A.row (144711 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 835717) := ⟨Elkies28.K28Z018.datum991.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144711 : Fin 149155) 835717
    Elkies28.K28Z018.datum991.translatedRoot Elkies28.K28Z018.datum992.translatedRoot Elkies28.K28Z018.datum993.translatedRoot
    Elkies28.K28Z018.datum991.exponent Elkies28.K28Z018.datum992.exponent Elkies28.K28Z018.datum993.exponent
    Elkies28.K28Z018.datum991.root Elkies28.K28Z018.datum992.root Elkies28.K28Z018.datum993.root
    66408 66409 66410
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum991 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum991 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum991 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum991 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum991 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum992 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum992 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum992 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum992 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum992 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum993 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum993 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum993 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66410, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144711) =
      [(66408, 2), (66409, 2), (66410, 2)])

/-- Fully split scalar CSR row 144712, above 835739. -/
theorem row_144712 : ordinaryPi (FullData.A.row (144712 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 835739) := ⟨Elkies28.K28Z018.datum995.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144712 : Fin 149155) 835739
    Elkies28.K28Z018.datum995.translatedRoot Elkies28.K28Z018.datum996.translatedRoot Elkies28.K28Z018.datum997.translatedRoot
    Elkies28.K28Z018.datum995.exponent Elkies28.K28Z018.datum996.exponent Elkies28.K28Z018.datum997.exponent
    Elkies28.K28Z018.datum995.root Elkies28.K28Z018.datum996.root Elkies28.K28Z018.datum997.root
    66412 66413 66414
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum995 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum995 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum995 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum995 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum995 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66412, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum996 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum996 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum996 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum996 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum996 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66413, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum997 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum997 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum997 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum997 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z018.datum997 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66414, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144712) =
      [(66412, 2), (66413, 2), (66414, 2)])

/-- Fully split scalar CSR row 144713, above 835831. -/
theorem row_144713 : ordinaryPi (FullData.A.row (144713 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 835831) := ⟨Elkies28.K28Z019.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144713 : Fin 149155) 835831
    Elkies28.K28Z019.datum003.translatedRoot Elkies28.K28Z019.datum004.translatedRoot Elkies28.K28Z019.datum005.translatedRoot
    Elkies28.K28Z019.datum003.exponent Elkies28.K28Z019.datum004.exponent Elkies28.K28Z019.datum005.exponent
    Elkies28.K28Z019.datum003.root Elkies28.K28Z019.datum004.root Elkies28.K28Z019.datum005.root
    66420 66421 66422
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum003 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum003 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum003 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum004 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum004 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum004 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum005 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum005 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum005 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66422, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144713) =
      [(66420, 2), (66421, 2), (66422, 2)])

/-- Fully split scalar CSR row 144714, above 835897. -/
theorem row_144714 : ordinaryPi (FullData.A.row (144714 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 835897) := ⟨Elkies28.K28Z019.datum008.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144714 : Fin 149155) 835897
    Elkies28.K28Z019.datum008.translatedRoot Elkies28.K28Z019.datum009.translatedRoot Elkies28.K28Z019.datum010.translatedRoot
    Elkies28.K28Z019.datum008.exponent Elkies28.K28Z019.datum009.exponent Elkies28.K28Z019.datum010.exponent
    Elkies28.K28Z019.datum008.root Elkies28.K28Z019.datum009.root Elkies28.K28Z019.datum010.root
    66425 66426 66427
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum008 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum008 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum008 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum009 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum009 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum009 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum010 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum010 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum010 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66427, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144714) =
      [(66425, 2), (66426, 2), (66427, 2)])

/-- Fully split scalar CSR row 144715, above 835909. -/
theorem row_144715 : ordinaryPi (FullData.A.row (144715 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 835909) := ⟨Elkies28.K28Z019.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144715 : Fin 149155) 835909
    Elkies28.K28Z019.datum011.translatedRoot Elkies28.K28Z019.datum012.translatedRoot Elkies28.K28Z019.datum013.translatedRoot
    Elkies28.K28Z019.datum011.exponent Elkies28.K28Z019.datum012.exponent Elkies28.K28Z019.datum013.exponent
    Elkies28.K28Z019.datum011.root Elkies28.K28Z019.datum012.root Elkies28.K28Z019.datum013.root
    66428 66429 66430
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum011 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum011 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum011 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum012 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum012 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum012 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum013 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum013 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum013 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66430, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144715) =
      [(66428, 2), (66429, 2), (66430, 2)])

/-- Fully split scalar CSR row 144716, above 835927. -/
theorem row_144716 : ordinaryPi (FullData.A.row (144716 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 835927) := ⟨Elkies28.K28Z019.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144716 : Fin 149155) 835927
    Elkies28.K28Z019.datum014.translatedRoot Elkies28.K28Z019.datum015.translatedRoot Elkies28.K28Z019.datum016.translatedRoot
    Elkies28.K28Z019.datum014.exponent Elkies28.K28Z019.datum015.exponent Elkies28.K28Z019.datum016.exponent
    Elkies28.K28Z019.datum014.root Elkies28.K28Z019.datum015.root Elkies28.K28Z019.datum016.root
    66431 66432 66433
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum014 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum014 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum014 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum015 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum015 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum015 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum016 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum016 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum016 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66433, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144716) =
      [(66431, 2), (66432, 2), (66433, 2)])

/-- Fully split scalar CSR row 144717, above 835951. -/
theorem row_144717 : ordinaryPi (FullData.A.row (144717 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 835951) := ⟨Elkies28.K28Z019.datum017.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144717 : Fin 149155) 835951
    Elkies28.K28Z019.datum017.translatedRoot Elkies28.K28Z019.datum018.translatedRoot Elkies28.K28Z019.datum019.translatedRoot
    Elkies28.K28Z019.datum017.exponent Elkies28.K28Z019.datum018.exponent Elkies28.K28Z019.datum019.exponent
    Elkies28.K28Z019.datum017.root Elkies28.K28Z019.datum018.root Elkies28.K28Z019.datum019.root
    66434 66435 66436
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum017 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum017 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum017 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66434, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum018 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum018 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum018 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum019 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum019 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum019 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66436, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144717) =
      [(66434, 2), (66435, 2), (66436, 2)])

/-- Fully split scalar CSR row 144718, above 835993. -/
theorem row_144718 : ordinaryPi (FullData.A.row (144718 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 835993) := ⟨Elkies28.K28Z019.datum024.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144718 : Fin 149155) 835993
    Elkies28.K28Z019.datum024.translatedRoot Elkies28.K28Z019.datum025.translatedRoot Elkies28.K28Z019.datum026.translatedRoot
    Elkies28.K28Z019.datum024.exponent Elkies28.K28Z019.datum025.exponent Elkies28.K28Z019.datum026.exponent
    Elkies28.K28Z019.datum024.root Elkies28.K28Z019.datum025.root Elkies28.K28Z019.datum026.root
    66441 66442 66443
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum024 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum024 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum024 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum025 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum025 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum025 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum026 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum026 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum026 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66443, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144718) =
      [(66441, 2), (66442, 2), (66443, 2)])

/-- Fully split scalar CSR row 144719, above 836063. -/
theorem row_144719 : ordinaryPi (FullData.A.row (144719 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 836063) := ⟨Elkies28.K28Z019.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144719 : Fin 149155) 836063
    Elkies28.K28Z019.datum028.translatedRoot Elkies28.K28Z019.datum029.translatedRoot Elkies28.K28Z019.datum030.translatedRoot
    Elkies28.K28Z019.datum028.exponent Elkies28.K28Z019.datum029.exponent Elkies28.K28Z019.datum030.exponent
    Elkies28.K28Z019.datum028.root Elkies28.K28Z019.datum029.root Elkies28.K28Z019.datum030.root
    66445 66446 66447
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum028 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum028 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum028 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum029 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum029 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum029 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum030 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum030 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum030 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66447, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144719) =
      [(66445, 2), (66446, 2), (66447, 2)])

/-- Fully split scalar CSR row 144720, above 836153. -/
theorem row_144720 : ordinaryPi (FullData.A.row (144720 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 836153) := ⟨Elkies28.K28Z019.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144720 : Fin 149155) 836153
    Elkies28.K28Z019.datum036.translatedRoot Elkies28.K28Z019.datum037.translatedRoot Elkies28.K28Z019.datum038.translatedRoot
    Elkies28.K28Z019.datum036.exponent Elkies28.K28Z019.datum037.exponent Elkies28.K28Z019.datum038.exponent
    Elkies28.K28Z019.datum036.root Elkies28.K28Z019.datum037.root Elkies28.K28Z019.datum038.root
    66453 66454 66455
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum036 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum036 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum036 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum037 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum037 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum037 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum038 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum038 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum038 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66455, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144720) =
      [(66453, 2), (66454, 2), (66455, 2)])

/-- Fully split scalar CSR row 144721, above 836159. -/
theorem row_144721 : ordinaryPi (FullData.A.row (144721 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 836159) := ⟨Elkies28.K28Z019.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144721 : Fin 149155) 836159
    Elkies28.K28Z019.datum039.translatedRoot Elkies28.K28Z019.datum040.translatedRoot Elkies28.K28Z019.datum041.translatedRoot
    Elkies28.K28Z019.datum039.exponent Elkies28.K28Z019.datum040.exponent Elkies28.K28Z019.datum041.exponent
    Elkies28.K28Z019.datum039.root Elkies28.K28Z019.datum040.root Elkies28.K28Z019.datum041.root
    66456 66457 66458
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum039 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum039 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum039 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum040 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum040 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum040 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum041 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum041 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum041 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66458, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144721) =
      [(66456, 2), (66457, 2), (66458, 2)])

/-- Fully split scalar CSR row 144722, above 836191. -/
theorem row_144722 : ordinaryPi (FullData.A.row (144722 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 836191) := ⟨Elkies28.K28Z019.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144722 : Fin 149155) 836191
    Elkies28.K28Z019.datum043.translatedRoot Elkies28.K28Z019.datum044.translatedRoot Elkies28.K28Z019.datum045.translatedRoot
    Elkies28.K28Z019.datum043.exponent Elkies28.K28Z019.datum044.exponent Elkies28.K28Z019.datum045.exponent
    Elkies28.K28Z019.datum043.root Elkies28.K28Z019.datum044.root Elkies28.K28Z019.datum045.root
    66460 66461 66462
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum043 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum043 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum043 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum044 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum044 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum044 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum045 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum045 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum045 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66462, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144722) =
      [(66460, 2), (66461, 2), (66462, 2)])

/-- Fully split scalar CSR row 144723, above 836369. -/
theorem row_144723 : ordinaryPi (FullData.A.row (144723 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 836369) := ⟨Elkies28.K28Z019.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144723 : Fin 149155) 836369
    Elkies28.K28Z019.datum050.translatedRoot Elkies28.K28Z019.datum051.translatedRoot Elkies28.K28Z019.datum052.translatedRoot
    Elkies28.K28Z019.datum050.exponent Elkies28.K28Z019.datum051.exponent Elkies28.K28Z019.datum052.exponent
    Elkies28.K28Z019.datum050.root Elkies28.K28Z019.datum051.root Elkies28.K28Z019.datum052.root
    66467 66468 66469
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum050 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum050 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum050 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum051 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum051 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum051 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum052 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum052 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum052 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66469, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144723) =
      [(66467, 2), (66468, 2), (66469, 2)])

/-- Fully split scalar CSR row 144724, above 836449. -/
theorem row_144724 : ordinaryPi (FullData.A.row (144724 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 836449) := ⟨Elkies28.K28Z019.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144724 : Fin 149155) 836449
    Elkies28.K28Z019.datum055.translatedRoot Elkies28.K28Z019.datum056.translatedRoot Elkies28.K28Z019.datum057.translatedRoot
    Elkies28.K28Z019.datum055.exponent Elkies28.K28Z019.datum056.exponent Elkies28.K28Z019.datum057.exponent
    Elkies28.K28Z019.datum055.root Elkies28.K28Z019.datum056.root Elkies28.K28Z019.datum057.root
    66472 66473 66474
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum055 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum055 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum055 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum056 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum056 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum056 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum057 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum057 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum057 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66474, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144724) =
      [(66472, 2), (66473, 2), (66474, 2)])

/-- Fully split scalar CSR row 144725, above 836611. -/
theorem row_144725 : ordinaryPi (FullData.A.row (144725 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 836611) := ⟨Elkies28.K28Z019.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144725 : Fin 149155) 836611
    Elkies28.K28Z019.datum063.translatedRoot Elkies28.K28Z019.datum064.translatedRoot Elkies28.K28Z019.datum065.translatedRoot
    Elkies28.K28Z019.datum063.exponent Elkies28.K28Z019.datum064.exponent Elkies28.K28Z019.datum065.exponent
    Elkies28.K28Z019.datum063.root Elkies28.K28Z019.datum064.root Elkies28.K28Z019.datum065.root
    66480 66481 66482
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum063 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum063 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum063 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66480, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum064 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum064 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum064 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum065 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum065 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum065 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66482, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144725) =
      [(66480, 2), (66481, 2), (66482, 2)])

/-- Fully split scalar CSR row 144726, above 836747. -/
theorem row_144726 : ordinaryPi (FullData.A.row (144726 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 836747) := ⟨Elkies28.K28Z019.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144726 : Fin 149155) 836747
    Elkies28.K28Z019.datum072.translatedRoot Elkies28.K28Z019.datum073.translatedRoot Elkies28.K28Z019.datum074.translatedRoot
    Elkies28.K28Z019.datum072.exponent Elkies28.K28Z019.datum073.exponent Elkies28.K28Z019.datum074.exponent
    Elkies28.K28Z019.datum072.root Elkies28.K28Z019.datum073.root Elkies28.K28Z019.datum074.root
    66489 66490 66491
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum072 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum072 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum072 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum073 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum073 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum073 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66490, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum074 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum074 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum074 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66491, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144726) =
      [(66489, 2), (66490, 2), (66491, 2)])

/-- Fully split scalar CSR row 144727, above 836873. -/
theorem row_144727 : ordinaryPi (FullData.A.row (144727 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 836873) := ⟨Elkies28.K28Z019.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144727 : Fin 149155) 836873
    Elkies28.K28Z019.datum078.translatedRoot Elkies28.K28Z019.datum079.translatedRoot Elkies28.K28Z019.datum080.translatedRoot
    Elkies28.K28Z019.datum078.exponent Elkies28.K28Z019.datum079.exponent Elkies28.K28Z019.datum080.exponent
    Elkies28.K28Z019.datum078.root Elkies28.K28Z019.datum079.root Elkies28.K28Z019.datum080.root
    66495 66496 66497
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum078 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum078 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum078 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum079 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum079 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum079 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum080 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum080 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum080 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66497, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144727) =
      [(66495, 2), (66496, 2), (66497, 2)])

/-- Fully split scalar CSR row 144728, above 836881. -/
theorem row_144728 : ordinaryPi (FullData.A.row (144728 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 836881) := ⟨Elkies28.K28Z019.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144728 : Fin 149155) 836881
    Elkies28.K28Z019.datum081.translatedRoot Elkies28.K28Z019.datum082.translatedRoot Elkies28.K28Z019.datum083.translatedRoot
    Elkies28.K28Z019.datum081.exponent Elkies28.K28Z019.datum082.exponent Elkies28.K28Z019.datum083.exponent
    Elkies28.K28Z019.datum081.root Elkies28.K28Z019.datum082.root Elkies28.K28Z019.datum083.root
    66498 66499 66500
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum081 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum081 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum081 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum082 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum082 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum082 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum083 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum083 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum083 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66500, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144728) =
      [(66498, 2), (66499, 2), (66500, 2)])

/-- Fully split scalar CSR row 144729, above 837283. -/
theorem row_144729 : ordinaryPi (FullData.A.row (144729 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 837283) := ⟨Elkies28.K28Z019.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144729 : Fin 149155) 837283
    Elkies28.K28Z019.datum095.translatedRoot Elkies28.K28Z019.datum096.translatedRoot Elkies28.K28Z019.datum097.translatedRoot
    Elkies28.K28Z019.datum095.exponent Elkies28.K28Z019.datum096.exponent Elkies28.K28Z019.datum097.exponent
    Elkies28.K28Z019.datum095.root Elkies28.K28Z019.datum096.root Elkies28.K28Z019.datum097.root
    66512 66513 66514
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum095 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum095 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum095 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum096 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum096 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum096 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum097 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum097 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum097 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66514, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144729) =
      [(66512, 2), (66513, 2), (66514, 2)])

/-- Fully split scalar CSR row 144730, above 837409. -/
theorem row_144730 : ordinaryPi (FullData.A.row (144730 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 837409) := ⟨Elkies28.K28Z019.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144730 : Fin 149155) 837409
    Elkies28.K28Z019.datum102.translatedRoot Elkies28.K28Z019.datum103.translatedRoot Elkies28.K28Z019.datum104.translatedRoot
    Elkies28.K28Z019.datum102.exponent Elkies28.K28Z019.datum103.exponent Elkies28.K28Z019.datum104.exponent
    Elkies28.K28Z019.datum102.root Elkies28.K28Z019.datum103.root Elkies28.K28Z019.datum104.root
    66519 66520 66521
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum102 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum102 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum102 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66519, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum103 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum103 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum103 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum104 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum104 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum104 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66521, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144730) =
      [(66519, 2), (66520, 2), (66521, 2)])

/-- Fully split scalar CSR row 144731, above 837461. -/
theorem row_144731 : ordinaryPi (FullData.A.row (144731 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 837461) := ⟨Elkies28.K28Z019.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144731 : Fin 149155) 837461
    Elkies28.K28Z019.datum107.translatedRoot Elkies28.K28Z019.datum108.translatedRoot Elkies28.K28Z019.datum109.translatedRoot
    Elkies28.K28Z019.datum107.exponent Elkies28.K28Z019.datum108.exponent Elkies28.K28Z019.datum109.exponent
    Elkies28.K28Z019.datum107.root Elkies28.K28Z019.datum108.root Elkies28.K28Z019.datum109.root
    66524 66525 66526
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum107 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum107 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum107 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum108 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum108 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum108 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum109 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum109 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum109 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66526, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144731) =
      [(66524, 2), (66525, 2), (66526, 2)])

/-- Fully split scalar CSR row 144732, above 837583. -/
theorem row_144732 : ordinaryPi (FullData.A.row (144732 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 837583) := ⟨Elkies28.K28Z019.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144732 : Fin 149155) 837583
    Elkies28.K28Z019.datum115.translatedRoot Elkies28.K28Z019.datum116.translatedRoot Elkies28.K28Z019.datum117.translatedRoot
    Elkies28.K28Z019.datum115.exponent Elkies28.K28Z019.datum116.exponent Elkies28.K28Z019.datum117.exponent
    Elkies28.K28Z019.datum115.root Elkies28.K28Z019.datum116.root Elkies28.K28Z019.datum117.root
    66532 66533 66534
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum115 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum115 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum115 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum116 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum116 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum116 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum117 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum117 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum117 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66534, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144732) =
      [(66532, 2), (66533, 2), (66534, 2)])

/-- Fully split scalar CSR row 144733, above 837659. -/
theorem row_144733 : ordinaryPi (FullData.A.row (144733 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 837659) := ⟨Elkies28.K28Z019.datum121.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144733 : Fin 149155) 837659
    Elkies28.K28Z019.datum121.translatedRoot Elkies28.K28Z019.datum122.translatedRoot Elkies28.K28Z019.datum123.translatedRoot
    Elkies28.K28Z019.datum121.exponent Elkies28.K28Z019.datum122.exponent Elkies28.K28Z019.datum123.exponent
    Elkies28.K28Z019.datum121.root Elkies28.K28Z019.datum122.root Elkies28.K28Z019.datum123.root
    66538 66539 66540
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum121 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum121 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum121 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum122 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum122 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum122 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum123 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum123 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum123 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66540, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144733) =
      [(66538, 2), (66539, 2), (66540, 2)])

/-- Fully split scalar CSR row 144734, above 837677. -/
theorem row_144734 : ordinaryPi (FullData.A.row (144734 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 837677) := ⟨Elkies28.K28Z019.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144734 : Fin 149155) 837677
    Elkies28.K28Z019.datum126.translatedRoot Elkies28.K28Z019.datum127.translatedRoot Elkies28.K28Z019.datum128.translatedRoot
    Elkies28.K28Z019.datum126.exponent Elkies28.K28Z019.datum127.exponent Elkies28.K28Z019.datum128.exponent
    Elkies28.K28Z019.datum126.root Elkies28.K28Z019.datum127.root Elkies28.K28Z019.datum128.root
    66543 66544 66545
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum126 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum126 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum126 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum127 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum127 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum127 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum128 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum128 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum128 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66545, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144734) =
      [(66543, 2), (66544, 2), (66545, 2)])

/-- Fully split scalar CSR row 144735, above 837797. -/
theorem row_144735 : ordinaryPi (FullData.A.row (144735 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 837797) := ⟨Elkies28.K28Z019.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144735 : Fin 149155) 837797
    Elkies28.K28Z019.datum133.translatedRoot Elkies28.K28Z019.datum134.translatedRoot Elkies28.K28Z019.datum135.translatedRoot
    Elkies28.K28Z019.datum133.exponent Elkies28.K28Z019.datum134.exponent Elkies28.K28Z019.datum135.exponent
    Elkies28.K28Z019.datum133.root Elkies28.K28Z019.datum134.root Elkies28.K28Z019.datum135.root
    66550 66551 66552
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum133 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum133 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum133 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum134 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum134 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum134 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum135 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum135 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum135 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66552, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144735) =
      [(66550, 2), (66551, 2), (66552, 2)])

/-- Fully split scalar CSR row 144736, above 837833. -/
theorem row_144736 : ordinaryPi (FullData.A.row (144736 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 837833) := ⟨Elkies28.K28Z019.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144736 : Fin 149155) 837833
    Elkies28.K28Z019.datum137.translatedRoot Elkies28.K28Z019.datum138.translatedRoot Elkies28.K28Z019.datum139.translatedRoot
    Elkies28.K28Z019.datum137.exponent Elkies28.K28Z019.datum138.exponent Elkies28.K28Z019.datum139.exponent
    Elkies28.K28Z019.datum137.root Elkies28.K28Z019.datum138.root Elkies28.K28Z019.datum139.root
    66554 66555 66556
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum137 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum137 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum137 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum138 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum138 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum138 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum139 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum139 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum139 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66556, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144736) =
      [(66554, 2), (66555, 2), (66556, 2)])

/-- Fully split scalar CSR row 144737, above 838037. -/
theorem row_144737 : ordinaryPi (FullData.A.row (144737 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 838037) := ⟨Elkies28.K28Z019.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144737 : Fin 149155) 838037
    Elkies28.K28Z019.datum148.translatedRoot Elkies28.K28Z019.datum149.translatedRoot Elkies28.K28Z019.datum150.translatedRoot
    Elkies28.K28Z019.datum148.exponent Elkies28.K28Z019.datum149.exponent Elkies28.K28Z019.datum150.exponent
    Elkies28.K28Z019.datum148.root Elkies28.K28Z019.datum149.root Elkies28.K28Z019.datum150.root
    66565 66566 66567
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum148 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum148 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum148 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum149 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum149 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum149 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum150 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum150 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum150 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66567, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144737) =
      [(66565, 2), (66566, 2), (66567, 2)])

/-- Fully split scalar CSR row 144738, above 838099. -/
theorem row_144738 : ordinaryPi (FullData.A.row (144738 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 838099) := ⟨Elkies28.K28Z019.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144738 : Fin 149155) 838099
    Elkies28.K28Z019.datum156.translatedRoot Elkies28.K28Z019.datum157.translatedRoot Elkies28.K28Z019.datum158.translatedRoot
    Elkies28.K28Z019.datum156.exponent Elkies28.K28Z019.datum157.exponent Elkies28.K28Z019.datum158.exponent
    Elkies28.K28Z019.datum156.root Elkies28.K28Z019.datum157.root Elkies28.K28Z019.datum158.root
    66573 66574 66575
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum156 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum156 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum156 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum157 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum157 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum157 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum158 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum158 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum158 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66575, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144738) =
      [(66573, 2), (66574, 2), (66575, 2)])

/-- Fully split scalar CSR row 144739, above 838157. -/
theorem row_144739 : ordinaryPi (FullData.A.row (144739 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 838157) := ⟨Elkies28.K28Z019.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144739 : Fin 149155) 838157
    Elkies28.K28Z019.datum162.translatedRoot Elkies28.K28Z019.datum163.translatedRoot Elkies28.K28Z019.datum164.translatedRoot
    Elkies28.K28Z019.datum162.exponent Elkies28.K28Z019.datum163.exponent Elkies28.K28Z019.datum164.exponent
    Elkies28.K28Z019.datum162.root Elkies28.K28Z019.datum163.root Elkies28.K28Z019.datum164.root
    66579 66580 66581
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum162 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum162 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum162 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum163 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum163 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum163 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum164 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum164 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum164 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66581, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144739) =
      [(66579, 2), (66580, 2), (66581, 2)])

/-- Fully split scalar CSR row 144740, above 838169. -/
theorem row_144740 : ordinaryPi (FullData.A.row (144740 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 838169) := ⟨Elkies28.K28Z019.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144740 : Fin 149155) 838169
    Elkies28.K28Z019.datum165.translatedRoot Elkies28.K28Z019.datum166.translatedRoot Elkies28.K28Z019.datum167.translatedRoot
    Elkies28.K28Z019.datum165.exponent Elkies28.K28Z019.datum166.exponent Elkies28.K28Z019.datum167.exponent
    Elkies28.K28Z019.datum165.root Elkies28.K28Z019.datum166.root Elkies28.K28Z019.datum167.root
    66582 66583 66584
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum165 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum165 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum165 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum166 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum166 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum166 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum167 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum167 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum167 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66584, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144740) =
      [(66582, 2), (66583, 2), (66584, 2)])

/-- Fully split scalar CSR row 144741, above 838193. -/
theorem row_144741 : ordinaryPi (FullData.A.row (144741 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 838193) := ⟨Elkies28.K28Z019.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144741 : Fin 149155) 838193
    Elkies28.K28Z019.datum168.translatedRoot Elkies28.K28Z019.datum169.translatedRoot Elkies28.K28Z019.datum170.translatedRoot
    Elkies28.K28Z019.datum168.exponent Elkies28.K28Z019.datum169.exponent Elkies28.K28Z019.datum170.exponent
    Elkies28.K28Z019.datum168.root Elkies28.K28Z019.datum169.root Elkies28.K28Z019.datum170.root
    66585 66586 66587
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum168 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum168 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum168 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum169 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum169 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum169 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum170 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum170 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum170 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66587, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144741) =
      [(66585, 2), (66586, 2), (66587, 2)])

/-- Fully split scalar CSR row 144742, above 838249. -/
theorem row_144742 : ordinaryPi (FullData.A.row (144742 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 838249) := ⟨Elkies28.K28Z019.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144742 : Fin 149155) 838249
    Elkies28.K28Z019.datum173.translatedRoot Elkies28.K28Z019.datum174.translatedRoot Elkies28.K28Z019.datum175.translatedRoot
    Elkies28.K28Z019.datum173.exponent Elkies28.K28Z019.datum174.exponent Elkies28.K28Z019.datum175.exponent
    Elkies28.K28Z019.datum173.root Elkies28.K28Z019.datum174.root Elkies28.K28Z019.datum175.root
    66590 66591 66592
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum173 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum173 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum173 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum174 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum174 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum174 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum175 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum175 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum175 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66592, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144742) =
      [(66590, 2), (66591, 2), (66592, 2)])

/-- Fully split scalar CSR row 144743, above 838379. -/
theorem row_144743 : ordinaryPi (FullData.A.row (144743 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 838379) := ⟨Elkies28.K28Z019.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144743 : Fin 149155) 838379
    Elkies28.K28Z019.datum179.translatedRoot Elkies28.K28Z019.datum180.translatedRoot Elkies28.K28Z019.datum181.translatedRoot
    Elkies28.K28Z019.datum179.exponent Elkies28.K28Z019.datum180.exponent Elkies28.K28Z019.datum181.exponent
    Elkies28.K28Z019.datum179.root Elkies28.K28Z019.datum180.root Elkies28.K28Z019.datum181.root
    66596 66597 66598
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum179 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum179 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum179 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum180 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum180 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum180 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum181 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum181 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum181 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66598, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144743) =
      [(66596, 2), (66597, 2), (66598, 2)])

/-- Fully split scalar CSR row 144744, above 838391. -/
theorem row_144744 : ordinaryPi (FullData.A.row (144744 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 838391) := ⟨Elkies28.K28Z019.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144744 : Fin 149155) 838391
    Elkies28.K28Z019.datum182.translatedRoot Elkies28.K28Z019.datum183.translatedRoot Elkies28.K28Z019.datum184.translatedRoot
    Elkies28.K28Z019.datum182.exponent Elkies28.K28Z019.datum183.exponent Elkies28.K28Z019.datum184.exponent
    Elkies28.K28Z019.datum182.root Elkies28.K28Z019.datum183.root Elkies28.K28Z019.datum184.root
    66599 66600 66601
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum182 ∈ Elkies28.K28C332.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum182 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum182 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum183 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum183 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum183 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66600, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum184 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum184 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum184 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66601, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144744) =
      [(66599, 2), (66600, 2), (66601, 2)])

/-- Fully split scalar CSR row 144745, above 838483. -/
theorem row_144745 : ordinaryPi (FullData.A.row (144745 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 838483) := ⟨Elkies28.K28Z019.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144745 : Fin 149155) 838483
    Elkies28.K28Z019.datum191.translatedRoot Elkies28.K28Z019.datum192.translatedRoot Elkies28.K28Z019.datum193.translatedRoot
    Elkies28.K28Z019.datum191.exponent Elkies28.K28Z019.datum192.exponent Elkies28.K28Z019.datum193.exponent
    Elkies28.K28Z019.datum191.root Elkies28.K28Z019.datum192.root Elkies28.K28Z019.datum193.root
    66608 66609 66610
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum191 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum191 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum191 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum192 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum192 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum192 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum193 ∈ Elkies28.K28C333.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum193 ∈ Elkies28.K28T00N041.rawData := by
        rw [Elkies28.K28T00N041.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum193 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z019.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨66610, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144745) =
      [(66608, 2), (66609, 2), (66610, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
