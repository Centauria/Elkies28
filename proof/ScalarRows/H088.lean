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
/-- Fully split scalar CSR row 142446, above 650189. -/
theorem row_142446 : ordinaryPi (FullData.A.row (142446 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 650189) := ⟨Elkies28.K28Z005.datum301.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142446 : Fin 149155) 650189
    Elkies28.K28Z005.datum301.translatedRoot Elkies28.K28Z005.datum302.translatedRoot Elkies28.K28Z005.datum303.translatedRoot
    Elkies28.K28Z005.datum301.exponent Elkies28.K28Z005.datum302.exponent Elkies28.K28Z005.datum303.exponent
    Elkies28.K28Z005.datum301.root Elkies28.K28Z005.datum302.root Elkies28.K28Z005.datum303.root
    52718 52719 52720
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum301 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum301 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum301 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum302 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum302 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum302 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum303 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum303 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum303 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52720, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142446) =
      [(52718, 2), (52719, 2), (52720, 2)])

/-- Fully split scalar CSR row 142447, above 650413. -/
theorem row_142447 : ordinaryPi (FullData.A.row (142447 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 650413) := ⟨Elkies28.K28Z005.datum310.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142447 : Fin 149155) 650413
    Elkies28.K28Z005.datum310.translatedRoot Elkies28.K28Z005.datum311.translatedRoot Elkies28.K28Z005.datum312.translatedRoot
    Elkies28.K28Z005.datum310.exponent Elkies28.K28Z005.datum311.exponent Elkies28.K28Z005.datum312.exponent
    Elkies28.K28Z005.datum310.root Elkies28.K28Z005.datum311.root Elkies28.K28Z005.datum312.root
    52727 52728 52729
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum310 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum310 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum310 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum311 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum311 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum311 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum312 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum312 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum312 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52729, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142447) =
      [(52727, 2), (52728, 2), (52729, 2)])

/-- Fully split scalar CSR row 142448, above 650543. -/
theorem row_142448 : ordinaryPi (FullData.A.row (142448 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 650543) := ⟨Elkies28.K28Z005.datum315.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142448 : Fin 149155) 650543
    Elkies28.K28Z005.datum315.translatedRoot Elkies28.K28Z005.datum316.translatedRoot Elkies28.K28Z005.datum317.translatedRoot
    Elkies28.K28Z005.datum315.exponent Elkies28.K28Z005.datum316.exponent Elkies28.K28Z005.datum317.exponent
    Elkies28.K28Z005.datum315.root Elkies28.K28Z005.datum316.root Elkies28.K28Z005.datum317.root
    52732 52733 52734
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum315 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum315 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum315 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum316 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum316 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum316 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum317 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum317 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum317 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52734, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142448) =
      [(52732, 2), (52733, 2), (52734, 2)])

/-- Fully split scalar CSR row 142449, above 650627. -/
theorem row_142449 : ordinaryPi (FullData.A.row (142449 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 650627) := ⟨Elkies28.K28Z005.datum322.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142449 : Fin 149155) 650627
    Elkies28.K28Z005.datum322.translatedRoot Elkies28.K28Z005.datum323.translatedRoot Elkies28.K28Z005.datum324.translatedRoot
    Elkies28.K28Z005.datum322.exponent Elkies28.K28Z005.datum323.exponent Elkies28.K28Z005.datum324.exponent
    Elkies28.K28Z005.datum322.root Elkies28.K28Z005.datum323.root Elkies28.K28Z005.datum324.root
    52739 52740 52741
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum322 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum322 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum322 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum323 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum323 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum323 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum324 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum324 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum324 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52741, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142449) =
      [(52739, 2), (52740, 2), (52741, 2)])

/-- Fully split scalar CSR row 142450, above 650759. -/
theorem row_142450 : ordinaryPi (FullData.A.row (142450 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 650759) := ⟨Elkies28.K28Z005.datum326.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142450 : Fin 149155) 650759
    Elkies28.K28Z005.datum326.translatedRoot Elkies28.K28Z005.datum327.translatedRoot Elkies28.K28Z005.datum328.translatedRoot
    Elkies28.K28Z005.datum326.exponent Elkies28.K28Z005.datum327.exponent Elkies28.K28Z005.datum328.exponent
    Elkies28.K28Z005.datum326.root Elkies28.K28Z005.datum327.root Elkies28.K28Z005.datum328.root
    52743 52744 52745
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum326 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum326 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum326 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum327 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum327 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum327 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum328 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum328 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum328 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52745, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142450) =
      [(52743, 2), (52744, 2), (52745, 2)])

/-- Fully split scalar CSR row 142451, above 650813. -/
theorem row_142451 : ordinaryPi (FullData.A.row (142451 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 650813) := ⟨Elkies28.K28Z005.datum331.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142451 : Fin 149155) 650813
    Elkies28.K28Z005.datum331.translatedRoot Elkies28.K28Z005.datum332.translatedRoot Elkies28.K28Z005.datum333.translatedRoot
    Elkies28.K28Z005.datum331.exponent Elkies28.K28Z005.datum332.exponent Elkies28.K28Z005.datum333.exponent
    Elkies28.K28Z005.datum331.root Elkies28.K28Z005.datum332.root Elkies28.K28Z005.datum333.root
    52748 52749 52750
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum331 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum331 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum331 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum332 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum332 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum332 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52749, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum333 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum333 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum333 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52750, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142451) =
      [(52748, 2), (52749, 2), (52750, 2)])

/-- Fully split scalar CSR row 142452, above 651071. -/
theorem row_142452 : ordinaryPi (FullData.A.row (142452 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 651071) := ⟨Elkies28.K28Z005.datum346.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142452 : Fin 149155) 651071
    Elkies28.K28Z005.datum346.translatedRoot Elkies28.K28Z005.datum347.translatedRoot Elkies28.K28Z005.datum348.translatedRoot
    Elkies28.K28Z005.datum346.exponent Elkies28.K28Z005.datum347.exponent Elkies28.K28Z005.datum348.exponent
    Elkies28.K28Z005.datum346.root Elkies28.K28Z005.datum347.root Elkies28.K28Z005.datum348.root
    52763 52764 52765
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum346 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum346 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum346 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum347 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum347 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum347 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum348 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum348 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum348 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52765, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142452) =
      [(52763, 2), (52764, 2), (52765, 2)])

/-- Fully split scalar CSR row 142453, above 651239. -/
theorem row_142453 : ordinaryPi (FullData.A.row (142453 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 651239) := ⟨Elkies28.K28Z005.datum358.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142453 : Fin 149155) 651239
    Elkies28.K28Z005.datum358.translatedRoot Elkies28.K28Z005.datum359.translatedRoot Elkies28.K28Z005.datum360.translatedRoot
    Elkies28.K28Z005.datum358.exponent Elkies28.K28Z005.datum359.exponent Elkies28.K28Z005.datum360.exponent
    Elkies28.K28Z005.datum358.root Elkies28.K28Z005.datum359.root Elkies28.K28Z005.datum360.root
    52775 52776 52777
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum358 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum358 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum358 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52775, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum359 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum359 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum359 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum360 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum360 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum360 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52777, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142453) =
      [(52775, 2), (52776, 2), (52777, 2)])

/-- Fully split scalar CSR row 142454, above 651251. -/
theorem row_142454 : ordinaryPi (FullData.A.row (142454 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 651251) := ⟨Elkies28.K28Z005.datum361.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142454 : Fin 149155) 651251
    Elkies28.K28Z005.datum361.translatedRoot Elkies28.K28Z005.datum362.translatedRoot Elkies28.K28Z005.datum363.translatedRoot
    Elkies28.K28Z005.datum361.exponent Elkies28.K28Z005.datum362.exponent Elkies28.K28Z005.datum363.exponent
    Elkies28.K28Z005.datum361.root Elkies28.K28Z005.datum362.root Elkies28.K28Z005.datum363.root
    52778 52779 52780
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum361 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum361 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum361 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum362 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum362 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum362 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum363 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum363 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum363 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52780, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142454) =
      [(52778, 2), (52779, 2), (52780, 2)])

/-- Fully split scalar CSR row 142455, above 651587. -/
theorem row_142455 : ordinaryPi (FullData.A.row (142455 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 651587) := ⟨Elkies28.K28Z005.datum376.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142455 : Fin 149155) 651587
    Elkies28.K28Z005.datum376.translatedRoot Elkies28.K28Z005.datum377.translatedRoot Elkies28.K28Z005.datum378.translatedRoot
    Elkies28.K28Z005.datum376.exponent Elkies28.K28Z005.datum377.exponent Elkies28.K28Z005.datum378.exponent
    Elkies28.K28Z005.datum376.root Elkies28.K28Z005.datum377.root Elkies28.K28Z005.datum378.root
    52793 52794 52795
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum376 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum376 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum376 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum377 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum377 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum377 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum378 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum378 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum378 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52795, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142455) =
      [(52793, 2), (52794, 2), (52795, 2)])

/-- Fully split scalar CSR row 142456, above 651689. -/
theorem row_142456 : ordinaryPi (FullData.A.row (142456 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 651689) := ⟨Elkies28.K28Z005.datum382.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142456 : Fin 149155) 651689
    Elkies28.K28Z005.datum382.translatedRoot Elkies28.K28Z005.datum383.translatedRoot Elkies28.K28Z005.datum384.translatedRoot
    Elkies28.K28Z005.datum382.exponent Elkies28.K28Z005.datum383.exponent Elkies28.K28Z005.datum384.exponent
    Elkies28.K28Z005.datum382.root Elkies28.K28Z005.datum383.root Elkies28.K28Z005.datum384.root
    52799 52800 52801
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum382 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum382 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum382 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum383 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum383 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum383 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum384 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum384 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum384 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52801, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142456) =
      [(52799, 2), (52800, 2), (52801, 2)])

/-- Fully split scalar CSR row 142457, above 651731. -/
theorem row_142457 : ordinaryPi (FullData.A.row (142457 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 651731) := ⟨Elkies28.K28Z005.datum386.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142457 : Fin 149155) 651731
    Elkies28.K28Z005.datum386.translatedRoot Elkies28.K28Z005.datum387.translatedRoot Elkies28.K28Z005.datum388.translatedRoot
    Elkies28.K28Z005.datum386.exponent Elkies28.K28Z005.datum387.exponent Elkies28.K28Z005.datum388.exponent
    Elkies28.K28Z005.datum386.root Elkies28.K28Z005.datum387.root Elkies28.K28Z005.datum388.root
    52803 52804 52805
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum386 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum386 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum386 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum387 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum387 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum387 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum388 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum388 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum388 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52805, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142457) =
      [(52803, 2), (52804, 2), (52805, 2)])

/-- Fully split scalar CSR row 142458, above 651793. -/
theorem row_142458 : ordinaryPi (FullData.A.row (142458 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 651793) := ⟨Elkies28.K28Z005.datum391.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142458 : Fin 149155) 651793
    Elkies28.K28Z005.datum391.translatedRoot Elkies28.K28Z005.datum392.translatedRoot Elkies28.K28Z005.datum393.translatedRoot
    Elkies28.K28Z005.datum391.exponent Elkies28.K28Z005.datum392.exponent Elkies28.K28Z005.datum393.exponent
    Elkies28.K28Z005.datum391.root Elkies28.K28Z005.datum392.root Elkies28.K28Z005.datum393.root
    52808 52809 52810
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum391 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum391 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum391 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum392 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum392 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum392 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum393 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum393 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum393 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52810, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142458) =
      [(52808, 2), (52809, 2), (52810, 2)])

/-- Fully split scalar CSR row 142459, above 651811. -/
theorem row_142459 : ordinaryPi (FullData.A.row (142459 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 651811) := ⟨Elkies28.K28Z005.datum394.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142459 : Fin 149155) 651811
    Elkies28.K28Z005.datum394.translatedRoot Elkies28.K28Z005.datum395.translatedRoot Elkies28.K28Z005.datum396.translatedRoot
    Elkies28.K28Z005.datum394.exponent Elkies28.K28Z005.datum395.exponent Elkies28.K28Z005.datum396.exponent
    Elkies28.K28Z005.datum394.root Elkies28.K28Z005.datum395.root Elkies28.K28Z005.datum396.root
    52811 52812 52813
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum394 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum394 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum394 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum395 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum395 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum395 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52812, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum396 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum396 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum396 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52813, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142459) =
      [(52811, 2), (52812, 2), (52813, 2)])

/-- Fully split scalar CSR row 142460, above 651863. -/
theorem row_142460 : ordinaryPi (FullData.A.row (142460 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 651863) := ⟨Elkies28.K28Z005.datum402.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142460 : Fin 149155) 651863
    Elkies28.K28Z005.datum402.translatedRoot Elkies28.K28Z005.datum403.translatedRoot Elkies28.K28Z005.datum404.translatedRoot
    Elkies28.K28Z005.datum402.exponent Elkies28.K28Z005.datum403.exponent Elkies28.K28Z005.datum404.exponent
    Elkies28.K28Z005.datum402.root Elkies28.K28Z005.datum403.root Elkies28.K28Z005.datum404.root
    52819 52820 52821
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum402 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum402 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum402 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum403 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum403 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum403 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum403 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum403 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum404 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum404 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum404 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum404 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum404 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52821, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142460) =
      [(52819, 2), (52820, 2), (52821, 2)])

/-- Fully split scalar CSR row 142461, above 651877. -/
theorem row_142461 : ordinaryPi (FullData.A.row (142461 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 651877) := ⟨Elkies28.K28Z005.datum406.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142461 : Fin 149155) 651877
    Elkies28.K28Z005.datum406.translatedRoot Elkies28.K28Z005.datum407.translatedRoot Elkies28.K28Z005.datum408.translatedRoot
    Elkies28.K28Z005.datum406.exponent Elkies28.K28Z005.datum407.exponent Elkies28.K28Z005.datum408.exponent
    Elkies28.K28Z005.datum406.root Elkies28.K28Z005.datum407.root Elkies28.K28Z005.datum408.root
    52823 52824 52825
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum406 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum406 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum406 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum406 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum406 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum407 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum407 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum407 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum407 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum407 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum408 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum408 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum408 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum408 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum408 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52825, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142461) =
      [(52823, 2), (52824, 2), (52825, 2)])

/-- Fully split scalar CSR row 142462, above 652081. -/
theorem row_142462 : ordinaryPi (FullData.A.row (142462 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 652081) := ⟨Elkies28.K28Z005.datum414.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142462 : Fin 149155) 652081
    Elkies28.K28Z005.datum414.translatedRoot Elkies28.K28Z005.datum415.translatedRoot Elkies28.K28Z005.datum416.translatedRoot
    Elkies28.K28Z005.datum414.exponent Elkies28.K28Z005.datum415.exponent Elkies28.K28Z005.datum416.exponent
    Elkies28.K28Z005.datum414.root Elkies28.K28Z005.datum415.root Elkies28.K28Z005.datum416.root
    52831 52832 52833
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum414 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum414 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum414 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum414 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum414 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52831, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum415 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum415 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum415 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum415 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum415 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum416 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum416 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum416 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52833, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142462) =
      [(52831, 2), (52832, 2), (52833, 2)])

/-- Fully split scalar CSR row 142463, above 652241. -/
theorem row_142463 : ordinaryPi (FullData.A.row (142463 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 652241) := ⟨Elkies28.K28Z005.datum422.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142463 : Fin 149155) 652241
    Elkies28.K28Z005.datum422.translatedRoot Elkies28.K28Z005.datum423.translatedRoot Elkies28.K28Z005.datum424.translatedRoot
    Elkies28.K28Z005.datum422.exponent Elkies28.K28Z005.datum423.exponent Elkies28.K28Z005.datum424.exponent
    Elkies28.K28Z005.datum422.root Elkies28.K28Z005.datum423.root Elkies28.K28Z005.datum424.root
    52839 52840 52841
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum422 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum422 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum422 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum423 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum423 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum423 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum424 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum424 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum424 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum424 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum424 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52841, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142463) =
      [(52839, 2), (52840, 2), (52841, 2)])

/-- Fully split scalar CSR row 142464, above 652357. -/
theorem row_142464 : ordinaryPi (FullData.A.row (142464 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 652357) := ⟨Elkies28.K28Z005.datum430.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142464 : Fin 149155) 652357
    Elkies28.K28Z005.datum430.translatedRoot Elkies28.K28Z005.datum431.translatedRoot Elkies28.K28Z005.datum432.translatedRoot
    Elkies28.K28Z005.datum430.exponent Elkies28.K28Z005.datum431.exponent Elkies28.K28Z005.datum432.exponent
    Elkies28.K28Z005.datum430.root Elkies28.K28Z005.datum431.root Elkies28.K28Z005.datum432.root
    52847 52848 52849
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum430 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum430 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum430 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum430 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum430 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52847, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum431 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum431 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum431 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum432 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum432 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum432 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52849, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142464) =
      [(52847, 2), (52848, 2), (52849, 2)])

/-- Fully split scalar CSR row 142465, above 652541. -/
theorem row_142465 : ordinaryPi (FullData.A.row (142465 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 652541) := ⟨Elkies28.K28Z005.datum441.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142465 : Fin 149155) 652541
    Elkies28.K28Z005.datum441.translatedRoot Elkies28.K28Z005.datum442.translatedRoot Elkies28.K28Z005.datum443.translatedRoot
    Elkies28.K28Z005.datum441.exponent Elkies28.K28Z005.datum442.exponent Elkies28.K28Z005.datum443.exponent
    Elkies28.K28Z005.datum441.root Elkies28.K28Z005.datum442.root Elkies28.K28Z005.datum443.root
    52858 52859 52860
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum441 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum441 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum441 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum442 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum442 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum442 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum443 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum443 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum443 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum443 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum443 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52860, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142465) =
      [(52858, 2), (52859, 2), (52860, 2)])

/-- Fully split scalar CSR row 142466, above 652543. -/
theorem row_142466 : ordinaryPi (FullData.A.row (142466 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 652543) := ⟨Elkies28.K28Z005.datum444.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142466 : Fin 149155) 652543
    Elkies28.K28Z005.datum444.translatedRoot Elkies28.K28Z005.datum445.translatedRoot Elkies28.K28Z005.datum446.translatedRoot
    Elkies28.K28Z005.datum444.exponent Elkies28.K28Z005.datum445.exponent Elkies28.K28Z005.datum446.exponent
    Elkies28.K28Z005.datum444.root Elkies28.K28Z005.datum445.root Elkies28.K28Z005.datum446.root
    52861 52862 52863
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum444 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum444 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum444 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum444 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum444 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum445 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum445 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum445 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum446 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum446 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum446 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52863, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142466) =
      [(52861, 2), (52862, 2), (52863, 2)])

/-- Fully split scalar CSR row 142467, above 652573. -/
theorem row_142467 : ordinaryPi (FullData.A.row (142467 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 652573) := ⟨Elkies28.K28Z005.datum449.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142467 : Fin 149155) 652573
    Elkies28.K28Z005.datum449.translatedRoot Elkies28.K28Z005.datum450.translatedRoot Elkies28.K28Z005.datum451.translatedRoot
    Elkies28.K28Z005.datum449.exponent Elkies28.K28Z005.datum450.exponent Elkies28.K28Z005.datum451.exponent
    Elkies28.K28Z005.datum449.root Elkies28.K28Z005.datum450.root Elkies28.K28Z005.datum451.root
    52866 52867 52868
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum449 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum449 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum449 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum449 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum449 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum450 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum450 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum450 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum450 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum450 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum451 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum451 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum451 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum451 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum451 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52868, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142467) =
      [(52866, 2), (52867, 2), (52868, 2)])

/-- Fully split scalar CSR row 142468, above 652591. -/
theorem row_142468 : ordinaryPi (FullData.A.row (142468 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 652591) := ⟨Elkies28.K28Z005.datum453.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142468 : Fin 149155) 652591
    Elkies28.K28Z005.datum453.translatedRoot Elkies28.K28Z005.datum454.translatedRoot Elkies28.K28Z005.datum455.translatedRoot
    Elkies28.K28Z005.datum453.exponent Elkies28.K28Z005.datum454.exponent Elkies28.K28Z005.datum455.exponent
    Elkies28.K28Z005.datum453.root Elkies28.K28Z005.datum454.root Elkies28.K28Z005.datum455.root
    52870 52871 52872
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum453 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum453 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum453 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum453 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum453 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52870, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum454 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum454 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum454 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum454 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum454 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52871, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum455 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum455 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum455 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum455 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum455 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52872, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142468) =
      [(52870, 2), (52871, 2), (52872, 2)])

/-- Fully split scalar CSR row 142469, above 652621. -/
theorem row_142469 : ordinaryPi (FullData.A.row (142469 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 652621) := ⟨Elkies28.K28Z005.datum458.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142469 : Fin 149155) 652621
    Elkies28.K28Z005.datum458.translatedRoot Elkies28.K28Z005.datum459.translatedRoot Elkies28.K28Z005.datum460.translatedRoot
    Elkies28.K28Z005.datum458.exponent Elkies28.K28Z005.datum459.exponent Elkies28.K28Z005.datum460.exponent
    Elkies28.K28Z005.datum458.root Elkies28.K28Z005.datum459.root Elkies28.K28Z005.datum460.root
    52875 52876 52877
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum458 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum458 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum458 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum459 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum459 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum459 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum459 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum459 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52876, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum460 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum460 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum460 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum460 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum460 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52877, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142469) =
      [(52875, 2), (52876, 2), (52877, 2)])

/-- Fully split scalar CSR row 142470, above 652657. -/
theorem row_142470 : ordinaryPi (FullData.A.row (142470 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 652657) := ⟨Elkies28.K28Z005.datum463.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142470 : Fin 149155) 652657
    Elkies28.K28Z005.datum463.translatedRoot Elkies28.K28Z005.datum464.translatedRoot Elkies28.K28Z005.datum465.translatedRoot
    Elkies28.K28Z005.datum463.exponent Elkies28.K28Z005.datum464.exponent Elkies28.K28Z005.datum465.exponent
    Elkies28.K28Z005.datum463.root Elkies28.K28Z005.datum464.root Elkies28.K28Z005.datum465.root
    52880 52881 52882
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum463 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum463 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum463 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum464 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum464 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum464 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum464 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum464 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum465 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum465 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum465 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum465 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum465 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52882, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142470) =
      [(52880, 2), (52881, 2), (52882, 2)])

/-- Fully split scalar CSR row 142471, above 652723. -/
theorem row_142471 : ordinaryPi (FullData.A.row (142471 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 652723) := ⟨Elkies28.K28Z005.datum467.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142471 : Fin 149155) 652723
    Elkies28.K28Z005.datum467.translatedRoot Elkies28.K28Z005.datum468.translatedRoot Elkies28.K28Z005.datum469.translatedRoot
    Elkies28.K28Z005.datum467.exponent Elkies28.K28Z005.datum468.exponent Elkies28.K28Z005.datum469.exponent
    Elkies28.K28Z005.datum467.root Elkies28.K28Z005.datum468.root Elkies28.K28Z005.datum469.root
    52884 52885 52886
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum467 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum467 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum467 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum467 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum467 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum468 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum468 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum468 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum468 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum468 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum469 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum469 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum469 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum469 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum469 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52886, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142471) =
      [(52884, 2), (52885, 2), (52886, 2)])

/-- Fully split scalar CSR row 142472, above 652741. -/
theorem row_142472 : ordinaryPi (FullData.A.row (142472 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 652741) := ⟨Elkies28.K28Z005.datum473.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142472 : Fin 149155) 652741
    Elkies28.K28Z005.datum473.translatedRoot Elkies28.K28Z005.datum474.translatedRoot Elkies28.K28Z005.datum475.translatedRoot
    Elkies28.K28Z005.datum473.exponent Elkies28.K28Z005.datum474.exponent Elkies28.K28Z005.datum475.exponent
    Elkies28.K28Z005.datum473.root Elkies28.K28Z005.datum474.root Elkies28.K28Z005.datum475.root
    52890 52891 52892
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum473 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum473 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum473 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum473 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum473 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum474 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum474 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum474 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum475 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum475 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum475 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum475 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum475 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52892, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142472) =
      [(52890, 2), (52891, 2), (52892, 2)])

/-- Fully split scalar CSR row 142473, above 652787. -/
theorem row_142473 : ordinaryPi (FullData.A.row (142473 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 652787) := ⟨Elkies28.K28Z005.datum478.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142473 : Fin 149155) 652787
    Elkies28.K28Z005.datum478.translatedRoot Elkies28.K28Z005.datum479.translatedRoot Elkies28.K28Z005.datum480.translatedRoot
    Elkies28.K28Z005.datum478.exponent Elkies28.K28Z005.datum479.exponent Elkies28.K28Z005.datum480.exponent
    Elkies28.K28Z005.datum478.root Elkies28.K28Z005.datum479.root Elkies28.K28Z005.datum480.root
    52895 52896 52897
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum478 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum478 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum478 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum479 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum479 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum479 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum480 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum480 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum480 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52897, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142473) =
      [(52895, 2), (52896, 2), (52897, 2)])

/-- Fully split scalar CSR row 142474, above 652811. -/
theorem row_142474 : ordinaryPi (FullData.A.row (142474 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 652811) := ⟨Elkies28.K28Z005.datum481.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142474 : Fin 149155) 652811
    Elkies28.K28Z005.datum481.translatedRoot Elkies28.K28Z005.datum482.translatedRoot Elkies28.K28Z005.datum483.translatedRoot
    Elkies28.K28Z005.datum481.exponent Elkies28.K28Z005.datum482.exponent Elkies28.K28Z005.datum483.exponent
    Elkies28.K28Z005.datum481.root Elkies28.K28Z005.datum482.root Elkies28.K28Z005.datum483.root
    52898 52899 52900
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum481 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum481 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum481 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum481 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum481 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52898, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum482 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum482 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum482 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum482 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum482 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum483 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum483 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum483 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum483 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum483 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52900, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142474) =
      [(52898, 2), (52899, 2), (52900, 2)])

/-- Fully split scalar CSR row 142475, above 652831. -/
theorem row_142475 : ordinaryPi (FullData.A.row (142475 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 652831) := ⟨Elkies28.K28Z005.datum484.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142475 : Fin 149155) 652831
    Elkies28.K28Z005.datum484.translatedRoot Elkies28.K28Z005.datum485.translatedRoot Elkies28.K28Z005.datum486.translatedRoot
    Elkies28.K28Z005.datum484.exponent Elkies28.K28Z005.datum485.exponent Elkies28.K28Z005.datum486.exponent
    Elkies28.K28Z005.datum484.root Elkies28.K28Z005.datum485.root Elkies28.K28Z005.datum486.root
    52901 52902 52903
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum484 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum484 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum484 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum484 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum484 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum485 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum485 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum485 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum485 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum485 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum486 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum486 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum486 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52903, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142475) =
      [(52901, 2), (52902, 2), (52903, 2)])

/-- Fully split scalar CSR row 142476, above 652837. -/
theorem row_142476 : ordinaryPi (FullData.A.row (142476 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 652837) := ⟨Elkies28.K28Z005.datum487.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142476 : Fin 149155) 652837
    Elkies28.K28Z005.datum487.translatedRoot Elkies28.K28Z005.datum488.translatedRoot Elkies28.K28Z005.datum489.translatedRoot
    Elkies28.K28Z005.datum487.exponent Elkies28.K28Z005.datum488.exponent Elkies28.K28Z005.datum489.exponent
    Elkies28.K28Z005.datum487.root Elkies28.K28Z005.datum488.root Elkies28.K28Z005.datum489.root
    52904 52905 52906
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum487 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum487 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum487 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum488 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum488 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum488 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum489 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum489 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum489 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum489 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum489 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52906, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142476) =
      [(52904, 2), (52905, 2), (52906, 2)])

/-- Fully split scalar CSR row 142477, above 652849. -/
theorem row_142477 : ordinaryPi (FullData.A.row (142477 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 652849) := ⟨Elkies28.K28Z005.datum490.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142477 : Fin 149155) 652849
    Elkies28.K28Z005.datum490.translatedRoot Elkies28.K28Z005.datum491.translatedRoot Elkies28.K28Z005.datum492.translatedRoot
    Elkies28.K28Z005.datum490.exponent Elkies28.K28Z005.datum491.exponent Elkies28.K28Z005.datum492.exponent
    Elkies28.K28Z005.datum490.root Elkies28.K28Z005.datum491.root Elkies28.K28Z005.datum492.root
    52907 52908 52909
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum490 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum490 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum490 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum490 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum490 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52907, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum491 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum491 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum491 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum491 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum491 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum492 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum492 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum492 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52909, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142477) =
      [(52907, 2), (52908, 2), (52909, 2)])

/-- Fully split scalar CSR row 142478, above 652853. -/
theorem row_142478 : ordinaryPi (FullData.A.row (142478 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 652853) := ⟨Elkies28.K28Z005.datum493.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142478 : Fin 149155) 652853
    Elkies28.K28Z005.datum493.translatedRoot Elkies28.K28Z005.datum494.translatedRoot Elkies28.K28Z005.datum495.translatedRoot
    Elkies28.K28Z005.datum493.exponent Elkies28.K28Z005.datum494.exponent Elkies28.K28Z005.datum495.exponent
    Elkies28.K28Z005.datum493.root Elkies28.K28Z005.datum494.root Elkies28.K28Z005.datum495.root
    52910 52911 52912
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum493 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum493 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum493 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum493 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum493 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum494 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum494 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum494 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum494 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum494 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum495 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum495 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum495 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum495 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum495 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52912, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142478) =
      [(52910, 2), (52911, 2), (52912, 2)])

/-- Fully split scalar CSR row 142479, above 652913. -/
theorem row_142479 : ordinaryPi (FullData.A.row (142479 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 652913) := ⟨Elkies28.K28Z005.datum499.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142479 : Fin 149155) 652913
    Elkies28.K28Z005.datum499.translatedRoot Elkies28.K28Z005.datum500.translatedRoot Elkies28.K28Z005.datum501.translatedRoot
    Elkies28.K28Z005.datum499.exponent Elkies28.K28Z005.datum500.exponent Elkies28.K28Z005.datum501.exponent
    Elkies28.K28Z005.datum499.root Elkies28.K28Z005.datum500.root Elkies28.K28Z005.datum501.root
    52916 52917 52918
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum499 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum499 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum499 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum499 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum499 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum500 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum500 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum500 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum500 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum500 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum501 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum501 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum501 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52918, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142479) =
      [(52916, 2), (52917, 2), (52918, 2)])

/-- Fully split scalar CSR row 142480, above 652957. -/
theorem row_142480 : ordinaryPi (FullData.A.row (142480 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 652957) := ⟨Elkies28.K28Z005.datum505.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142480 : Fin 149155) 652957
    Elkies28.K28Z005.datum505.translatedRoot Elkies28.K28Z005.datum506.translatedRoot Elkies28.K28Z005.datum507.translatedRoot
    Elkies28.K28Z005.datum505.exponent Elkies28.K28Z005.datum506.exponent Elkies28.K28Z005.datum507.exponent
    Elkies28.K28Z005.datum505.root Elkies28.K28Z005.datum506.root Elkies28.K28Z005.datum507.root
    52922 52923 52924
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum505 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum505 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum505 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum506 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum506 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum506 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum507 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum507 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum507 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52924, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142480) =
      [(52922, 2), (52923, 2), (52924, 2)])

/-- Fully split scalar CSR row 142481, above 653281. -/
theorem row_142481 : ordinaryPi (FullData.A.row (142481 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 653281) := ⟨Elkies28.K28Z005.datum519.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142481 : Fin 149155) 653281
    Elkies28.K28Z005.datum519.translatedRoot Elkies28.K28Z005.datum520.translatedRoot Elkies28.K28Z005.datum521.translatedRoot
    Elkies28.K28Z005.datum519.exponent Elkies28.K28Z005.datum520.exponent Elkies28.K28Z005.datum521.exponent
    Elkies28.K28Z005.datum519.root Elkies28.K28Z005.datum520.root Elkies28.K28Z005.datum521.root
    52936 52937 52938
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum519 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum519 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum519 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum519 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum519 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52936, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum520 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum520 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum520 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum520 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum520 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum521 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum521 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum521 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum521 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum521 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52938, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142481) =
      [(52936, 2), (52937, 2), (52938, 2)])

/-- Fully split scalar CSR row 142482, above 653357. -/
theorem row_142482 : ordinaryPi (FullData.A.row (142482 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 653357) := ⟨Elkies28.K28Z005.datum523.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142482 : Fin 149155) 653357
    Elkies28.K28Z005.datum523.translatedRoot Elkies28.K28Z005.datum524.translatedRoot Elkies28.K28Z005.datum525.translatedRoot
    Elkies28.K28Z005.datum523.exponent Elkies28.K28Z005.datum524.exponent Elkies28.K28Z005.datum525.exponent
    Elkies28.K28Z005.datum523.root Elkies28.K28Z005.datum524.root Elkies28.K28Z005.datum525.root
    52940 52941 52942
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum523 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum523 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum523 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum524 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum524 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum524 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum524 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum524 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52941, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum525 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum525 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum525 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum525 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum525 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52942, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142482) =
      [(52940, 2), (52941, 2), (52942, 2)])

/-- Fully split scalar CSR row 142483, above 653507. -/
theorem row_142483 : ordinaryPi (FullData.A.row (142483 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 653507) := ⟨Elkies28.K28Z005.datum531.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142483 : Fin 149155) 653507
    Elkies28.K28Z005.datum531.translatedRoot Elkies28.K28Z005.datum532.translatedRoot Elkies28.K28Z005.datum533.translatedRoot
    Elkies28.K28Z005.datum531.exponent Elkies28.K28Z005.datum532.exponent Elkies28.K28Z005.datum533.exponent
    Elkies28.K28Z005.datum531.root Elkies28.K28Z005.datum532.root Elkies28.K28Z005.datum533.root
    52948 52949 52950
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum531 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum531 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum531 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum531 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum531 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum532 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum532 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum532 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum532 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum532 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum533 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum533 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum533 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum533 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum533 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52950, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142483) =
      [(52948, 2), (52949, 2), (52950, 2)])

/-- Fully split scalar CSR row 142484, above 653539. -/
theorem row_142484 : ordinaryPi (FullData.A.row (142484 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 653539) := ⟨Elkies28.K28Z005.datum536.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142484 : Fin 149155) 653539
    Elkies28.K28Z005.datum536.translatedRoot Elkies28.K28Z005.datum537.translatedRoot Elkies28.K28Z005.datum538.translatedRoot
    Elkies28.K28Z005.datum536.exponent Elkies28.K28Z005.datum537.exponent Elkies28.K28Z005.datum538.exponent
    Elkies28.K28Z005.datum536.root Elkies28.K28Z005.datum537.root Elkies28.K28Z005.datum538.root
    52953 52954 52955
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum536 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum536 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum536 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum537 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum537 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum537 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum538 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum538 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum538 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52955, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142484) =
      [(52953, 2), (52954, 2), (52955, 2)])

/-- Fully split scalar CSR row 142485, above 653687. -/
theorem row_142485 : ordinaryPi (FullData.A.row (142485 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 653687) := ⟨Elkies28.K28Z005.datum545.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142485 : Fin 149155) 653687
    Elkies28.K28Z005.datum545.translatedRoot Elkies28.K28Z005.datum546.translatedRoot Elkies28.K28Z005.datum547.translatedRoot
    Elkies28.K28Z005.datum545.exponent Elkies28.K28Z005.datum546.exponent Elkies28.K28Z005.datum547.exponent
    Elkies28.K28Z005.datum545.root Elkies28.K28Z005.datum546.root Elkies28.K28Z005.datum547.root
    52962 52963 52964
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum545 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum545 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum545 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum545 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum545 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum546 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum546 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum546 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum547 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum547 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum547 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum547 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum547 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52964, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142485) =
      [(52962, 2), (52963, 2), (52964, 2)])

/-- Fully split scalar CSR row 142486, above 653761. -/
theorem row_142486 : ordinaryPi (FullData.A.row (142486 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 653761) := ⟨Elkies28.K28Z005.datum550.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142486 : Fin 149155) 653761
    Elkies28.K28Z005.datum550.translatedRoot Elkies28.K28Z005.datum551.translatedRoot Elkies28.K28Z005.datum552.translatedRoot
    Elkies28.K28Z005.datum550.exponent Elkies28.K28Z005.datum551.exponent Elkies28.K28Z005.datum552.exponent
    Elkies28.K28Z005.datum550.root Elkies28.K28Z005.datum551.root Elkies28.K28Z005.datum552.root
    52967 52968 52969
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum550 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum550 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum550 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum551 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum551 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum551 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum551 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum551 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum552 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum552 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum552 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52969, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142486) =
      [(52967, 2), (52968, 2), (52969, 2)])

/-- Fully split scalar CSR row 142487, above 653789. -/
theorem row_142487 : ordinaryPi (FullData.A.row (142487 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 653789) := ⟨Elkies28.K28Z005.datum554.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142487 : Fin 149155) 653789
    Elkies28.K28Z005.datum554.translatedRoot Elkies28.K28Z005.datum555.translatedRoot Elkies28.K28Z005.datum556.translatedRoot
    Elkies28.K28Z005.datum554.exponent Elkies28.K28Z005.datum555.exponent Elkies28.K28Z005.datum556.exponent
    Elkies28.K28Z005.datum554.root Elkies28.K28Z005.datum555.root Elkies28.K28Z005.datum556.root
    52971 52972 52973
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum554 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum554 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum554 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum554 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum554 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum555 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum555 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum555 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum555 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum555 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum556 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum556 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum556 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52973, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142487) =
      [(52971, 2), (52972, 2), (52973, 2)])

/-- Fully split scalar CSR row 142488, above 653903. -/
theorem row_142488 : ordinaryPi (FullData.A.row (142488 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 653903) := ⟨Elkies28.K28Z005.datum563.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142488 : Fin 149155) 653903
    Elkies28.K28Z005.datum563.translatedRoot Elkies28.K28Z005.datum564.translatedRoot Elkies28.K28Z005.datum565.translatedRoot
    Elkies28.K28Z005.datum563.exponent Elkies28.K28Z005.datum564.exponent Elkies28.K28Z005.datum565.exponent
    Elkies28.K28Z005.datum563.root Elkies28.K28Z005.datum564.root Elkies28.K28Z005.datum565.root
    52980 52981 52982
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum563 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum563 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum563 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum564 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum564 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum564 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum565 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum565 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum565 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum565 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum565 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52982, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142488) =
      [(52980, 2), (52981, 2), (52982, 2)])

/-- Fully split scalar CSR row 142489, above 653951. -/
theorem row_142489 : ordinaryPi (FullData.A.row (142489 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 653951) := ⟨Elkies28.K28Z005.datum569.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142489 : Fin 149155) 653951
    Elkies28.K28Z005.datum569.translatedRoot Elkies28.K28Z005.datum570.translatedRoot Elkies28.K28Z005.datum571.translatedRoot
    Elkies28.K28Z005.datum569.exponent Elkies28.K28Z005.datum570.exponent Elkies28.K28Z005.datum571.exponent
    Elkies28.K28Z005.datum569.root Elkies28.K28Z005.datum570.root Elkies28.K28Z005.datum571.root
    52986 52987 52988
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum569 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum569 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum569 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum569 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum569 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52986, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum570 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum570 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum570 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum570 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum570 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum571 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum571 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum571 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52988, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142489) =
      [(52986, 2), (52987, 2), (52988, 2)])

/-- Fully split scalar CSR row 142490, above 653993. -/
theorem row_142490 : ordinaryPi (FullData.A.row (142490 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 653993) := ⟨Elkies28.K28Z005.datum575.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142490 : Fin 149155) 653993
    Elkies28.K28Z005.datum575.translatedRoot Elkies28.K28Z005.datum576.translatedRoot Elkies28.K28Z005.datum577.translatedRoot
    Elkies28.K28Z005.datum575.exponent Elkies28.K28Z005.datum576.exponent Elkies28.K28Z005.datum577.exponent
    Elkies28.K28Z005.datum575.root Elkies28.K28Z005.datum576.root Elkies28.K28Z005.datum577.root
    52992 52993 52994
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum575 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum575 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum575 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum575 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum575 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum576 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum576 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum576 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum577 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum577 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum577 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum577 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum577 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52994, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142490) =
      [(52992, 2), (52993, 2), (52994, 2)])

/-- Fully split scalar CSR row 142491, above 654047. -/
theorem row_142491 : ordinaryPi (FullData.A.row (142491 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 654047) := ⟨Elkies28.K28Z005.datum581.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142491 : Fin 149155) 654047
    Elkies28.K28Z005.datum581.translatedRoot Elkies28.K28Z005.datum582.translatedRoot Elkies28.K28Z005.datum583.translatedRoot
    Elkies28.K28Z005.datum581.exponent Elkies28.K28Z005.datum582.exponent Elkies28.K28Z005.datum583.exponent
    Elkies28.K28Z005.datum581.root Elkies28.K28Z005.datum582.root Elkies28.K28Z005.datum583.root
    52998 52999 53000
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum581 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum581 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum581 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum581 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum581 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum582 ∈ Elkies28.K28C264.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum582 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum582 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum582 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum582 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum583 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum583 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum583 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53000, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142491) =
      [(52998, 2), (52999, 2), (53000, 2)])

/-- Fully split scalar CSR row 142492, above 654163. -/
theorem row_142492 : ordinaryPi (FullData.A.row (142492 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 654163) := ⟨Elkies28.K28Z005.datum589.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142492 : Fin 149155) 654163
    Elkies28.K28Z005.datum589.translatedRoot Elkies28.K28Z005.datum590.translatedRoot Elkies28.K28Z005.datum591.translatedRoot
    Elkies28.K28Z005.datum589.exponent Elkies28.K28Z005.datum590.exponent Elkies28.K28Z005.datum591.exponent
    Elkies28.K28Z005.datum589.root Elkies28.K28Z005.datum590.root Elkies28.K28Z005.datum591.root
    53006 53007 53008
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum589 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum589 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum589 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum589 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum589 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53006, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum590 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum590 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum590 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum590 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum590 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum591 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum591 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum591 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum591 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum591 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53008, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142492) =
      [(53006, 2), (53007, 2), (53008, 2)])

/-- Fully split scalar CSR row 142493, above 654301. -/
theorem row_142493 : ordinaryPi (FullData.A.row (142493 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 654301) := ⟨Elkies28.K28Z005.datum602.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142493 : Fin 149155) 654301
    Elkies28.K28Z005.datum602.translatedRoot Elkies28.K28Z005.datum603.translatedRoot Elkies28.K28Z005.datum604.translatedRoot
    Elkies28.K28Z005.datum602.exponent Elkies28.K28Z005.datum603.exponent Elkies28.K28Z005.datum604.exponent
    Elkies28.K28Z005.datum602.root Elkies28.K28Z005.datum603.root Elkies28.K28Z005.datum604.root
    53019 53020 53021
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum602 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum602 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum602 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum602 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum602 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum603 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum603 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum603 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum603 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum603 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum604 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum604 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum604 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum604 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum604 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53021, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142493) =
      [(53019, 2), (53020, 2), (53021, 2)])

/-- Fully split scalar CSR row 142494, above 654307. -/
theorem row_142494 : ordinaryPi (FullData.A.row (142494 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 654307) := ⟨Elkies28.K28Z005.datum605.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142494 : Fin 149155) 654307
    Elkies28.K28Z005.datum605.translatedRoot Elkies28.K28Z005.datum606.translatedRoot Elkies28.K28Z005.datum607.translatedRoot
    Elkies28.K28Z005.datum605.exponent Elkies28.K28Z005.datum606.exponent Elkies28.K28Z005.datum607.exponent
    Elkies28.K28Z005.datum605.root Elkies28.K28Z005.datum606.root Elkies28.K28Z005.datum607.root
    53022 53023 53024
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum605 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum605 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum605 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum605 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum605 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum606 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum606 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum606 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum606 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum606 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum607 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum607 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum607 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum607 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum607 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53024, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142494) =
      [(53022, 2), (53023, 2), (53024, 2)])

/-- Fully split scalar CSR row 142495, above 654371. -/
theorem row_142495 : ordinaryPi (FullData.A.row (142495 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 654371) := ⟨Elkies28.K28Z005.datum610.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142495 : Fin 149155) 654371
    Elkies28.K28Z005.datum610.translatedRoot Elkies28.K28Z005.datum611.translatedRoot Elkies28.K28Z005.datum612.translatedRoot
    Elkies28.K28Z005.datum610.exponent Elkies28.K28Z005.datum611.exponent Elkies28.K28Z005.datum612.exponent
    Elkies28.K28Z005.datum610.root Elkies28.K28Z005.datum611.root Elkies28.K28Z005.datum612.root
    53027 53028 53029
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum610 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum610 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum610 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum611 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum611 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum611 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum611 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum611 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum612 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum612 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum612 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum612 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum612 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53029, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142495) =
      [(53027, 2), (53028, 2), (53029, 2)])

/-- Fully split scalar CSR row 142496, above 654509. -/
theorem row_142496 : ordinaryPi (FullData.A.row (142496 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 654509) := ⟨Elkies28.K28Z005.datum616.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142496 : Fin 149155) 654509
    Elkies28.K28Z005.datum616.translatedRoot Elkies28.K28Z005.datum617.translatedRoot Elkies28.K28Z005.datum618.translatedRoot
    Elkies28.K28Z005.datum616.exponent Elkies28.K28Z005.datum617.exponent Elkies28.K28Z005.datum618.exponent
    Elkies28.K28Z005.datum616.root Elkies28.K28Z005.datum617.root Elkies28.K28Z005.datum618.root
    53033 53034 53035
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum616 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum616 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum616 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum617 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum617 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum617 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum617 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum617 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum618 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum618 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum618 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum618 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum618 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53035, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142496) =
      [(53033, 2), (53034, 2), (53035, 2)])

/-- Fully split scalar CSR row 142497, above 654553. -/
theorem row_142497 : ordinaryPi (FullData.A.row (142497 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 654553) := ⟨Elkies28.K28Z005.datum620.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142497 : Fin 149155) 654553
    Elkies28.K28Z005.datum620.translatedRoot Elkies28.K28Z005.datum621.translatedRoot Elkies28.K28Z005.datum622.translatedRoot
    Elkies28.K28Z005.datum620.exponent Elkies28.K28Z005.datum621.exponent Elkies28.K28Z005.datum622.exponent
    Elkies28.K28Z005.datum620.root Elkies28.K28Z005.datum621.root Elkies28.K28Z005.datum622.root
    53037 53038 53039
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum620 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum620 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum620 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum620 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum620 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum621 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum621 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum621 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum622 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum622 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum622 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53039, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142497) =
      [(53037, 2), (53038, 2), (53039, 2)])

/-- Fully split scalar CSR row 142498, above 654587. -/
theorem row_142498 : ordinaryPi (FullData.A.row (142498 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 654587) := ⟨Elkies28.K28Z005.datum624.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142498 : Fin 149155) 654587
    Elkies28.K28Z005.datum624.translatedRoot Elkies28.K28Z005.datum625.translatedRoot Elkies28.K28Z005.datum626.translatedRoot
    Elkies28.K28Z005.datum624.exponent Elkies28.K28Z005.datum625.exponent Elkies28.K28Z005.datum626.exponent
    Elkies28.K28Z005.datum624.root Elkies28.K28Z005.datum625.root Elkies28.K28Z005.datum626.root
    53041 53042 53043
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum624 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum624 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum624 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum624 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum624 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53041, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum625 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum625 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum625 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum625 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum625 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum626 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum626 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum626 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53043, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142498) =
      [(53041, 2), (53042, 2), (53043, 2)])

/-- Fully split scalar CSR row 142499, above 654593. -/
theorem row_142499 : ordinaryPi (FullData.A.row (142499 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 654593) := ⟨Elkies28.K28Z005.datum627.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142499 : Fin 149155) 654593
    Elkies28.K28Z005.datum627.translatedRoot Elkies28.K28Z005.datum628.translatedRoot Elkies28.K28Z005.datum629.translatedRoot
    Elkies28.K28Z005.datum627.exponent Elkies28.K28Z005.datum628.exponent Elkies28.K28Z005.datum629.exponent
    Elkies28.K28Z005.datum627.root Elkies28.K28Z005.datum628.root Elkies28.K28Z005.datum629.root
    53044 53045 53046
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum627 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum627 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum627 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum627 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum627 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum628 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum628 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum628 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum628 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum628 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum629 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum629 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum629 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum629 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum629 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53046, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142499) =
      [(53044, 2), (53045, 2), (53046, 2)])

/-- Fully split scalar CSR row 142500, above 654679. -/
theorem row_142500 : ordinaryPi (FullData.A.row (142500 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 654679) := ⟨Elkies28.K28Z005.datum635.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142500 : Fin 149155) 654679
    Elkies28.K28Z005.datum635.translatedRoot Elkies28.K28Z005.datum636.translatedRoot Elkies28.K28Z005.datum637.translatedRoot
    Elkies28.K28Z005.datum635.exponent Elkies28.K28Z005.datum636.exponent Elkies28.K28Z005.datum637.exponent
    Elkies28.K28Z005.datum635.root Elkies28.K28Z005.datum636.root Elkies28.K28Z005.datum637.root
    53052 53053 53054
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum635 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum635 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum635 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum636 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum636 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum636 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum636 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum636 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum637 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum637 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum637 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum637 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum637 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53054, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142500) =
      [(53052, 2), (53053, 2), (53054, 2)])

/-- Fully split scalar CSR row 142501, above 654781. -/
theorem row_142501 : ordinaryPi (FullData.A.row (142501 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 654781) := ⟨Elkies28.K28Z005.datum642.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142501 : Fin 149155) 654781
    Elkies28.K28Z005.datum642.translatedRoot Elkies28.K28Z005.datum643.translatedRoot Elkies28.K28Z005.datum644.translatedRoot
    Elkies28.K28Z005.datum642.exponent Elkies28.K28Z005.datum643.exponent Elkies28.K28Z005.datum644.exponent
    Elkies28.K28Z005.datum642.root Elkies28.K28Z005.datum643.root Elkies28.K28Z005.datum644.root
    53059 53060 53061
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum642 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum642 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum642 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum643 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum643 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum643 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum644 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum644 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum644 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53061, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142501) =
      [(53059, 2), (53060, 2), (53061, 2)])

/-- Fully split scalar CSR row 142502, above 654839. -/
theorem row_142502 : ordinaryPi (FullData.A.row (142502 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 654839) := ⟨Elkies28.K28Z005.datum649.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142502 : Fin 149155) 654839
    Elkies28.K28Z005.datum649.translatedRoot Elkies28.K28Z005.datum650.translatedRoot Elkies28.K28Z005.datum651.translatedRoot
    Elkies28.K28Z005.datum649.exponent Elkies28.K28Z005.datum650.exponent Elkies28.K28Z005.datum651.exponent
    Elkies28.K28Z005.datum649.root Elkies28.K28Z005.datum650.root Elkies28.K28Z005.datum651.root
    53066 53067 53068
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum649 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum649 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum649 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum649 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum649 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum650 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum650 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum650 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum651 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum651 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum651 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum651 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum651 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53068, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142502) =
      [(53066, 2), (53067, 2), (53068, 2)])

/-- Fully split scalar CSR row 142503, above 654853. -/
theorem row_142503 : ordinaryPi (FullData.A.row (142503 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 654853) := ⟨Elkies28.K28Z005.datum652.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142503 : Fin 149155) 654853
    Elkies28.K28Z005.datum652.translatedRoot Elkies28.K28Z005.datum653.translatedRoot Elkies28.K28Z005.datum654.translatedRoot
    Elkies28.K28Z005.datum652.exponent Elkies28.K28Z005.datum653.exponent Elkies28.K28Z005.datum654.exponent
    Elkies28.K28Z005.datum652.root Elkies28.K28Z005.datum653.root Elkies28.K28Z005.datum654.root
    53069 53070 53071
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum652 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum652 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum652 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum653 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum653 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum653 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum654 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum654 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum654 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53071, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142503) =
      [(53069, 2), (53070, 2), (53071, 2)])

/-- Fully split scalar CSR row 142504, above 655229. -/
theorem row_142504 : ordinaryPi (FullData.A.row (142504 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 655229) := ⟨Elkies28.K28Z005.datum666.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142504 : Fin 149155) 655229
    Elkies28.K28Z005.datum666.translatedRoot Elkies28.K28Z005.datum667.translatedRoot Elkies28.K28Z005.datum668.translatedRoot
    Elkies28.K28Z005.datum666.exponent Elkies28.K28Z005.datum667.exponent Elkies28.K28Z005.datum668.exponent
    Elkies28.K28Z005.datum666.root Elkies28.K28Z005.datum667.root Elkies28.K28Z005.datum668.root
    53083 53084 53085
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum666 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum666 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum666 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum667 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum667 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum667 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum667 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum667 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum668 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum668 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum668 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53085, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142504) =
      [(53083, 2), (53084, 2), (53085, 2)])

/-- Fully split scalar CSR row 142505, above 655243. -/
theorem row_142505 : ordinaryPi (FullData.A.row (142505 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 655243) := ⟨Elkies28.K28Z005.datum670.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142505 : Fin 149155) 655243
    Elkies28.K28Z005.datum670.translatedRoot Elkies28.K28Z005.datum671.translatedRoot Elkies28.K28Z005.datum672.translatedRoot
    Elkies28.K28Z005.datum670.exponent Elkies28.K28Z005.datum671.exponent Elkies28.K28Z005.datum672.exponent
    Elkies28.K28Z005.datum670.root Elkies28.K28Z005.datum671.root Elkies28.K28Z005.datum672.root
    53087 53088 53089
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum670 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum670 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum670 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum671 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum671 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum671 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum671 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum671 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum672 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum672 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum672 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum672 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum672 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53089, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142505) =
      [(53087, 2), (53088, 2), (53089, 2)])

/-- Fully split scalar CSR row 142506, above 655267. -/
theorem row_142506 : ordinaryPi (FullData.A.row (142506 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 655267) := ⟨Elkies28.K28Z005.datum674.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142506 : Fin 149155) 655267
    Elkies28.K28Z005.datum674.translatedRoot Elkies28.K28Z005.datum675.translatedRoot Elkies28.K28Z005.datum676.translatedRoot
    Elkies28.K28Z005.datum674.exponent Elkies28.K28Z005.datum675.exponent Elkies28.K28Z005.datum676.exponent
    Elkies28.K28Z005.datum674.root Elkies28.K28Z005.datum675.root Elkies28.K28Z005.datum676.root
    53091 53092 53093
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum674 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum674 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum674 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum675 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum675 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum675 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum676 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum676 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum676 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53093, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142506) =
      [(53091, 2), (53092, 2), (53093, 2)])

/-- Fully split scalar CSR row 142507, above 655757. -/
theorem row_142507 : ordinaryPi (FullData.A.row (142507 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 655757) := ⟨Elkies28.K28Z005.datum700.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142507 : Fin 149155) 655757
    Elkies28.K28Z005.datum700.translatedRoot Elkies28.K28Z005.datum701.translatedRoot Elkies28.K28Z005.datum702.translatedRoot
    Elkies28.K28Z005.datum700.exponent Elkies28.K28Z005.datum701.exponent Elkies28.K28Z005.datum702.exponent
    Elkies28.K28Z005.datum700.root Elkies28.K28Z005.datum701.root Elkies28.K28Z005.datum702.root
    53117 53118 53119
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum700 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum700 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum700 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum701 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum701 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum701 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum702 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum702 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum702 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum702 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum702 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53119, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142507) =
      [(53117, 2), (53118, 2), (53119, 2)])

/-- Fully split scalar CSR row 142508, above 655909. -/
theorem row_142508 : ordinaryPi (FullData.A.row (142508 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 655909) := ⟨Elkies28.K28Z005.datum706.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142508 : Fin 149155) 655909
    Elkies28.K28Z005.datum706.translatedRoot Elkies28.K28Z005.datum707.translatedRoot Elkies28.K28Z005.datum708.translatedRoot
    Elkies28.K28Z005.datum706.exponent Elkies28.K28Z005.datum707.exponent Elkies28.K28Z005.datum708.exponent
    Elkies28.K28Z005.datum706.root Elkies28.K28Z005.datum707.root Elkies28.K28Z005.datum708.root
    53123 53124 53125
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum706 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum706 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum706 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum706 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum706 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum707 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum707 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum707 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum707 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum707 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum708 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum708 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum708 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum708 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum708 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53125, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142508) =
      [(53123, 2), (53124, 2), (53125, 2)])

/-- Fully split scalar CSR row 142509, above 655961. -/
theorem row_142509 : ordinaryPi (FullData.A.row (142509 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 655961) := ⟨Elkies28.K28Z005.datum711.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142509 : Fin 149155) 655961
    Elkies28.K28Z005.datum711.translatedRoot Elkies28.K28Z005.datum712.translatedRoot Elkies28.K28Z005.datum713.translatedRoot
    Elkies28.K28Z005.datum711.exponent Elkies28.K28Z005.datum712.exponent Elkies28.K28Z005.datum713.exponent
    Elkies28.K28Z005.datum711.root Elkies28.K28Z005.datum712.root Elkies28.K28Z005.datum713.root
    53128 53129 53130
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum711 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum711 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum711 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum712 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum712 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum712 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum713 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum713 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum713 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum713 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum713 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53130, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142509) =
      [(53128, 2), (53129, 2), (53130, 2)])

/-- Fully split scalar CSR row 142510, above 656237. -/
theorem row_142510 : ordinaryPi (FullData.A.row (142510 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 656237) := ⟨Elkies28.K28Z005.datum722.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142510 : Fin 149155) 656237
    Elkies28.K28Z005.datum722.translatedRoot Elkies28.K28Z005.datum723.translatedRoot Elkies28.K28Z005.datum724.translatedRoot
    Elkies28.K28Z005.datum722.exponent Elkies28.K28Z005.datum723.exponent Elkies28.K28Z005.datum724.exponent
    Elkies28.K28Z005.datum722.root Elkies28.K28Z005.datum723.root Elkies28.K28Z005.datum724.root
    53139 53140 53141
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum722 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum722 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum722 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum722 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum722 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum723 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum723 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum723 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum723 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum723 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53140, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum724 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum724 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum724 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum724 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum724 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53141, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142510) =
      [(53139, 2), (53140, 2), (53141, 2)])

/-- Fully split scalar CSR row 142511, above 656311. -/
theorem row_142511 : ordinaryPi (FullData.A.row (142511 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 656311) := ⟨Elkies28.K28Z005.datum730.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142511 : Fin 149155) 656311
    Elkies28.K28Z005.datum730.translatedRoot Elkies28.K28Z005.datum731.translatedRoot Elkies28.K28Z005.datum732.translatedRoot
    Elkies28.K28Z005.datum730.exponent Elkies28.K28Z005.datum731.exponent Elkies28.K28Z005.datum732.exponent
    Elkies28.K28Z005.datum730.root Elkies28.K28Z005.datum731.root Elkies28.K28Z005.datum732.root
    53147 53148 53149
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum730 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum730 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum730 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum730 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum730 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum731 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum731 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum731 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum731 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum731 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum732 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum732 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum732 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum732 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum732 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53149, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142511) =
      [(53147, 2), (53148, 2), (53149, 2)])

/-- Fully split scalar CSR row 142512, above 656519. -/
theorem row_142512 : ordinaryPi (FullData.A.row (142512 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 656519) := ⟨Elkies28.K28Z005.datum743.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142512 : Fin 149155) 656519
    Elkies28.K28Z005.datum743.translatedRoot Elkies28.K28Z005.datum744.translatedRoot Elkies28.K28Z005.datum745.translatedRoot
    Elkies28.K28Z005.datum743.exponent Elkies28.K28Z005.datum744.exponent Elkies28.K28Z005.datum745.exponent
    Elkies28.K28Z005.datum743.root Elkies28.K28Z005.datum744.root Elkies28.K28Z005.datum745.root
    53160 53161 53162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum743 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum743 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum743 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum743 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum743 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum744 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum744 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum744 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum744 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum744 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum745 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum745 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum745 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum745 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum745 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142512) =
      [(53160, 2), (53161, 2), (53162, 2)])

/-- Fully split scalar CSR row 142513, above 656527. -/
theorem row_142513 : ordinaryPi (FullData.A.row (142513 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 656527) := ⟨Elkies28.K28Z005.datum746.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142513 : Fin 149155) 656527
    Elkies28.K28Z005.datum746.translatedRoot Elkies28.K28Z005.datum747.translatedRoot Elkies28.K28Z005.datum748.translatedRoot
    Elkies28.K28Z005.datum746.exponent Elkies28.K28Z005.datum747.exponent Elkies28.K28Z005.datum748.exponent
    Elkies28.K28Z005.datum746.root Elkies28.K28Z005.datum747.root Elkies28.K28Z005.datum748.root
    53163 53164 53165
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum746 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum746 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum746 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum747 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum747 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum747 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum748 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum748 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum748 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53165, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142513) =
      [(53163, 2), (53164, 2), (53165, 2)])

/-- Fully split scalar CSR row 142514, above 656891. -/
theorem row_142514 : ordinaryPi (FullData.A.row (142514 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 656891) := ⟨Elkies28.K28Z005.datum761.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142514 : Fin 149155) 656891
    Elkies28.K28Z005.datum761.translatedRoot Elkies28.K28Z005.datum762.translatedRoot Elkies28.K28Z005.datum763.translatedRoot
    Elkies28.K28Z005.datum761.exponent Elkies28.K28Z005.datum762.exponent Elkies28.K28Z005.datum763.exponent
    Elkies28.K28Z005.datum761.root Elkies28.K28Z005.datum762.root Elkies28.K28Z005.datum763.root
    53178 53179 53180
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum761 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum761 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum761 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum762 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum762 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum762 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum762 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum762 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum763 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum763 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum763 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53180, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142514) =
      [(53178, 2), (53179, 2), (53180, 2)])

/-- Fully split scalar CSR row 142515, above 657049. -/
theorem row_142515 : ordinaryPi (FullData.A.row (142515 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 657049) := ⟨Elkies28.K28Z005.datum773.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142515 : Fin 149155) 657049
    Elkies28.K28Z005.datum773.translatedRoot Elkies28.K28Z005.datum774.translatedRoot Elkies28.K28Z005.datum775.translatedRoot
    Elkies28.K28Z005.datum773.exponent Elkies28.K28Z005.datum774.exponent Elkies28.K28Z005.datum775.exponent
    Elkies28.K28Z005.datum773.root Elkies28.K28Z005.datum774.root Elkies28.K28Z005.datum775.root
    53190 53191 53192
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum773 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum773 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum773 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum774 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum774 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum774 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum775 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum775 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum775 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum775 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum775 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53192, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142515) =
      [(53190, 2), (53191, 2), (53192, 2)])

/-- Fully split scalar CSR row 142516, above 657091. -/
theorem row_142516 : ordinaryPi (FullData.A.row (142516 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 657091) := ⟨Elkies28.K28Z005.datum777.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142516 : Fin 149155) 657091
    Elkies28.K28Z005.datum777.translatedRoot Elkies28.K28Z005.datum778.translatedRoot Elkies28.K28Z005.datum779.translatedRoot
    Elkies28.K28Z005.datum777.exponent Elkies28.K28Z005.datum778.exponent Elkies28.K28Z005.datum779.exponent
    Elkies28.K28Z005.datum777.root Elkies28.K28Z005.datum778.root Elkies28.K28Z005.datum779.root
    53194 53195 53196
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum777 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum777 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum777 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum777 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum777 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum778 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum778 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum778 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum779 ∈ Elkies28.K28C265.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum779 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum779 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53196, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142516) =
      [(53194, 2), (53195, 2), (53196, 2)])

/-- Fully split scalar CSR row 142517, above 657323. -/
theorem row_142517 : ordinaryPi (FullData.A.row (142517 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 657323) := ⟨Elkies28.K28Z005.datum792.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142517 : Fin 149155) 657323
    Elkies28.K28Z005.datum792.translatedRoot Elkies28.K28Z005.datum793.translatedRoot Elkies28.K28Z005.datum794.translatedRoot
    Elkies28.K28Z005.datum792.exponent Elkies28.K28Z005.datum793.exponent Elkies28.K28Z005.datum794.exponent
    Elkies28.K28Z005.datum792.root Elkies28.K28Z005.datum793.root Elkies28.K28Z005.datum794.root
    53209 53210 53211
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum792 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum792 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum792 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum793 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum793 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum793 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum794 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum794 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum794 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum794 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum794 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53211, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142517) =
      [(53209, 2), (53210, 2), (53211, 2)])

/-- Fully split scalar CSR row 142518, above 657403. -/
theorem row_142518 : ordinaryPi (FullData.A.row (142518 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 657403) := ⟨Elkies28.K28Z005.datum798.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142518 : Fin 149155) 657403
    Elkies28.K28Z005.datum798.translatedRoot Elkies28.K28Z005.datum799.translatedRoot Elkies28.K28Z005.datum800.translatedRoot
    Elkies28.K28Z005.datum798.exponent Elkies28.K28Z005.datum799.exponent Elkies28.K28Z005.datum800.exponent
    Elkies28.K28Z005.datum798.root Elkies28.K28Z005.datum799.root Elkies28.K28Z005.datum800.root
    53215 53216 53217
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum798 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum798 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum798 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53215, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum799 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum799 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum799 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum799 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum799 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum800 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum800 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum800 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum800 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum800 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53217, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142518) =
      [(53215, 2), (53216, 2), (53217, 2)])

/-- Fully split scalar CSR row 142519, above 657523. -/
theorem row_142519 : ordinaryPi (FullData.A.row (142519 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 657523) := ⟨Elkies28.K28Z005.datum805.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142519 : Fin 149155) 657523
    Elkies28.K28Z005.datum805.translatedRoot Elkies28.K28Z005.datum806.translatedRoot Elkies28.K28Z005.datum807.translatedRoot
    Elkies28.K28Z005.datum805.exponent Elkies28.K28Z005.datum806.exponent Elkies28.K28Z005.datum807.exponent
    Elkies28.K28Z005.datum805.root Elkies28.K28Z005.datum806.root Elkies28.K28Z005.datum807.root
    53222 53223 53224
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum805 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum805 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum805 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum806 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum806 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum806 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum806 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum806 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum807 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum807 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum807 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum807 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum807 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53224, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142519) =
      [(53222, 2), (53223, 2), (53224, 2)])

/-- Fully split scalar CSR row 142520, above 657529. -/
theorem row_142520 : ordinaryPi (FullData.A.row (142520 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 657529) := ⟨Elkies28.K28Z005.datum808.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142520 : Fin 149155) 657529
    Elkies28.K28Z005.datum808.translatedRoot Elkies28.K28Z005.datum809.translatedRoot Elkies28.K28Z005.datum810.translatedRoot
    Elkies28.K28Z005.datum808.exponent Elkies28.K28Z005.datum809.exponent Elkies28.K28Z005.datum810.exponent
    Elkies28.K28Z005.datum808.root Elkies28.K28Z005.datum809.root Elkies28.K28Z005.datum810.root
    53225 53226 53227
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum808 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum808 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum808 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum808 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum808 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum809 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum809 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum809 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum809 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum809 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum810 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum810 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum810 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum810 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum810 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53227, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142520) =
      [(53225, 2), (53226, 2), (53227, 2)])

/-- Fully split scalar CSR row 142521, above 657581. -/
theorem row_142521 : ordinaryPi (FullData.A.row (142521 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 657581) := ⟨Elkies28.K28Z005.datum813.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142521 : Fin 149155) 657581
    Elkies28.K28Z005.datum813.translatedRoot Elkies28.K28Z005.datum814.translatedRoot Elkies28.K28Z005.datum815.translatedRoot
    Elkies28.K28Z005.datum813.exponent Elkies28.K28Z005.datum814.exponent Elkies28.K28Z005.datum815.exponent
    Elkies28.K28Z005.datum813.root Elkies28.K28Z005.datum814.root Elkies28.K28Z005.datum815.root
    53230 53231 53232
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum813 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum813 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum813 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum813 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum813 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum814 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum814 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum814 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum814 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum814 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum815 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum815 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum815 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum815 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum815 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53232, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142521) =
      [(53230, 2), (53231, 2), (53232, 2)])

/-- Fully split scalar CSR row 142522, above 657653. -/
theorem row_142522 : ordinaryPi (FullData.A.row (142522 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 657653) := ⟨Elkies28.K28Z005.datum820.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142522 : Fin 149155) 657653
    Elkies28.K28Z005.datum820.translatedRoot Elkies28.K28Z005.datum821.translatedRoot Elkies28.K28Z005.datum822.translatedRoot
    Elkies28.K28Z005.datum820.exponent Elkies28.K28Z005.datum821.exponent Elkies28.K28Z005.datum822.exponent
    Elkies28.K28Z005.datum820.root Elkies28.K28Z005.datum821.root Elkies28.K28Z005.datum822.root
    53237 53238 53239
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum820 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum820 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum820 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum820 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum820 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum821 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum821 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum821 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum821 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum821 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum822 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum822 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum822 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum822 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum822 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53239, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142522) =
      [(53237, 2), (53238, 2), (53239, 2)])

/-- Fully split scalar CSR row 142523, above 657911. -/
theorem row_142523 : ordinaryPi (FullData.A.row (142523 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 657911) := ⟨Elkies28.K28Z005.datum831.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142523 : Fin 149155) 657911
    Elkies28.K28Z005.datum831.translatedRoot Elkies28.K28Z005.datum832.translatedRoot Elkies28.K28Z005.datum833.translatedRoot
    Elkies28.K28Z005.datum831.exponent Elkies28.K28Z005.datum832.exponent Elkies28.K28Z005.datum833.exponent
    Elkies28.K28Z005.datum831.root Elkies28.K28Z005.datum832.root Elkies28.K28Z005.datum833.root
    53248 53249 53250
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum831 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum831 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum831 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum831 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum831 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum832 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum832 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum832 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum833 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum833 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum833 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53250, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142523) =
      [(53248, 2), (53249, 2), (53250, 2)])

/-- Fully split scalar CSR row 142524, above 657959. -/
theorem row_142524 : ordinaryPi (FullData.A.row (142524 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 657959) := ⟨Elkies28.K28Z005.datum836.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142524 : Fin 149155) 657959
    Elkies28.K28Z005.datum836.translatedRoot Elkies28.K28Z005.datum837.translatedRoot Elkies28.K28Z005.datum838.translatedRoot
    Elkies28.K28Z005.datum836.exponent Elkies28.K28Z005.datum837.exponent Elkies28.K28Z005.datum838.exponent
    Elkies28.K28Z005.datum836.root Elkies28.K28Z005.datum837.root Elkies28.K28Z005.datum838.root
    53253 53254 53255
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum836 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum836 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum836 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum837 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum837 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum837 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum837 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum837 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum838 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum838 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum838 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53255, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142524) =
      [(53253, 2), (53254, 2), (53255, 2)])

/-- Fully split scalar CSR row 142525, above 658127. -/
theorem row_142525 : ordinaryPi (FullData.A.row (142525 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 658127) := ⟨Elkies28.K28Z005.datum847.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142525 : Fin 149155) 658127
    Elkies28.K28Z005.datum847.translatedRoot Elkies28.K28Z005.datum848.translatedRoot Elkies28.K28Z005.datum849.translatedRoot
    Elkies28.K28Z005.datum847.exponent Elkies28.K28Z005.datum848.exponent Elkies28.K28Z005.datum849.exponent
    Elkies28.K28Z005.datum847.root Elkies28.K28Z005.datum848.root Elkies28.K28Z005.datum849.root
    53264 53265 53266
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum847 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum847 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum847 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum848 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum848 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum848 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum849 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum849 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum849 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53266, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142525) =
      [(53264, 2), (53265, 2), (53266, 2)])

/-- Fully split scalar CSR row 142526, above 658211. -/
theorem row_142526 : ordinaryPi (FullData.A.row (142526 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 658211) := ⟨Elkies28.K28Z005.datum856.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142526 : Fin 149155) 658211
    Elkies28.K28Z005.datum856.translatedRoot Elkies28.K28Z005.datum857.translatedRoot Elkies28.K28Z005.datum858.translatedRoot
    Elkies28.K28Z005.datum856.exponent Elkies28.K28Z005.datum857.exponent Elkies28.K28Z005.datum858.exponent
    Elkies28.K28Z005.datum856.root Elkies28.K28Z005.datum857.root Elkies28.K28Z005.datum858.root
    53273 53274 53275
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum856 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum856 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum856 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum857 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum857 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum857 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum858 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum858 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum858 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53275, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142526) =
      [(53273, 2), (53274, 2), (53275, 2)])

/-- Fully split scalar CSR row 142527, above 658247. -/
theorem row_142527 : ordinaryPi (FullData.A.row (142527 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 658247) := ⟨Elkies28.K28Z005.datum860.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142527 : Fin 149155) 658247
    Elkies28.K28Z005.datum860.translatedRoot Elkies28.K28Z005.datum861.translatedRoot Elkies28.K28Z005.datum862.translatedRoot
    Elkies28.K28Z005.datum860.exponent Elkies28.K28Z005.datum861.exponent Elkies28.K28Z005.datum862.exponent
    Elkies28.K28Z005.datum860.root Elkies28.K28Z005.datum861.root Elkies28.K28Z005.datum862.root
    53277 53278 53279
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum860 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum860 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum860 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum860 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum860 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum861 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum861 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum861 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum861 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum861 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53278, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum862 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum862 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum862 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum862 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum862 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53279, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142527) =
      [(53277, 2), (53278, 2), (53279, 2)])

/-- Fully split scalar CSR row 142528, above 658253. -/
theorem row_142528 : ordinaryPi (FullData.A.row (142528 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 658253) := ⟨Elkies28.K28Z005.datum863.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142528 : Fin 149155) 658253
    Elkies28.K28Z005.datum863.translatedRoot Elkies28.K28Z005.datum864.translatedRoot Elkies28.K28Z005.datum865.translatedRoot
    Elkies28.K28Z005.datum863.exponent Elkies28.K28Z005.datum864.exponent Elkies28.K28Z005.datum865.exponent
    Elkies28.K28Z005.datum863.root Elkies28.K28Z005.datum864.root Elkies28.K28Z005.datum865.root
    53280 53281 53282
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum863 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum863 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum863 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum863 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum863 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53280, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum864 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum864 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum864 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum864 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum864 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum865 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum865 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum865 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum865 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum865 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53282, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142528) =
      [(53280, 2), (53281, 2), (53282, 2)])

/-- Fully split scalar CSR row 142529, above 658403. -/
theorem row_142529 : ordinaryPi (FullData.A.row (142529 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 658403) := ⟨Elkies28.K28Z005.datum873.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142529 : Fin 149155) 658403
    Elkies28.K28Z005.datum873.translatedRoot Elkies28.K28Z005.datum874.translatedRoot Elkies28.K28Z005.datum875.translatedRoot
    Elkies28.K28Z005.datum873.exponent Elkies28.K28Z005.datum874.exponent Elkies28.K28Z005.datum875.exponent
    Elkies28.K28Z005.datum873.root Elkies28.K28Z005.datum874.root Elkies28.K28Z005.datum875.root
    53290 53291 53292
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum873 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum873 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum873 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum873 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum873 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum874 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum874 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum874 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum874 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum874 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53291, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum875 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum875 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum875 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum875 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum875 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53292, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142529) =
      [(53290, 2), (53291, 2), (53292, 2)])

/-- Fully split scalar CSR row 142530, above 658453. -/
theorem row_142530 : ordinaryPi (FullData.A.row (142530 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 658453) := ⟨Elkies28.K28Z005.datum877.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142530 : Fin 149155) 658453
    Elkies28.K28Z005.datum877.translatedRoot Elkies28.K28Z005.datum878.translatedRoot Elkies28.K28Z005.datum879.translatedRoot
    Elkies28.K28Z005.datum877.exponent Elkies28.K28Z005.datum878.exponent Elkies28.K28Z005.datum879.exponent
    Elkies28.K28Z005.datum877.root Elkies28.K28Z005.datum878.root Elkies28.K28Z005.datum879.root
    53294 53295 53296
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum877 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum877 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum877 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum877 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum877 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum878 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum878 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum878 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum878 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum878 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53295, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum879 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum879 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum879 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum879 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum879 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53296, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142530) =
      [(53294, 2), (53295, 2), (53296, 2)])

/-- Fully split scalar CSR row 142531, above 658841. -/
theorem row_142531 : ordinaryPi (FullData.A.row (142531 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 658841) := ⟨Elkies28.K28Z005.datum893.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142531 : Fin 149155) 658841
    Elkies28.K28Z005.datum893.translatedRoot Elkies28.K28Z005.datum894.translatedRoot Elkies28.K28Z005.datum895.translatedRoot
    Elkies28.K28Z005.datum893.exponent Elkies28.K28Z005.datum894.exponent Elkies28.K28Z005.datum895.exponent
    Elkies28.K28Z005.datum893.root Elkies28.K28Z005.datum894.root Elkies28.K28Z005.datum895.root
    53310 53311 53312
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum893 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum893 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum893 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum894 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum894 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum894 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum894 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum894 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53311, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum895 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum895 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum895 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum895 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum895 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53312, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142531) =
      [(53310, 2), (53311, 2), (53312, 2)])

/-- Fully split scalar CSR row 142532, above 658961. -/
theorem row_142532 : ordinaryPi (FullData.A.row (142532 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 658961) := ⟨Elkies28.K28Z005.datum901.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142532 : Fin 149155) 658961
    Elkies28.K28Z005.datum901.translatedRoot Elkies28.K28Z005.datum902.translatedRoot Elkies28.K28Z005.datum903.translatedRoot
    Elkies28.K28Z005.datum901.exponent Elkies28.K28Z005.datum902.exponent Elkies28.K28Z005.datum903.exponent
    Elkies28.K28Z005.datum901.root Elkies28.K28Z005.datum902.root Elkies28.K28Z005.datum903.root
    53318 53319 53320
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum901 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum901 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum901 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum901 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum901 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum902 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum902 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum902 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum902 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum902 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum903 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum903 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum903 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum903 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum903 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53320, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142532) =
      [(53318, 2), (53319, 2), (53320, 2)])

/-- Fully split scalar CSR row 142533, above 658963. -/
theorem row_142533 : ordinaryPi (FullData.A.row (142533 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 658963) := ⟨Elkies28.K28Z005.datum904.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142533 : Fin 149155) 658963
    Elkies28.K28Z005.datum904.translatedRoot Elkies28.K28Z005.datum905.translatedRoot Elkies28.K28Z005.datum906.translatedRoot
    Elkies28.K28Z005.datum904.exponent Elkies28.K28Z005.datum905.exponent Elkies28.K28Z005.datum906.exponent
    Elkies28.K28Z005.datum904.root Elkies28.K28Z005.datum905.root Elkies28.K28Z005.datum906.root
    53321 53322 53323
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum904 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum904 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum904 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum904 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum904 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum905 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum905 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum905 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum905 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum905 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum906 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum906 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum906 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53323, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142533) =
      [(53321, 2), (53322, 2), (53323, 2)])

/-- Fully split scalar CSR row 142534, above 659059. -/
theorem row_142534 : ordinaryPi (FullData.A.row (142534 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 659059) := ⟨Elkies28.K28Z005.datum911.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142534 : Fin 149155) 659059
    Elkies28.K28Z005.datum911.translatedRoot Elkies28.K28Z005.datum912.translatedRoot Elkies28.K28Z005.datum913.translatedRoot
    Elkies28.K28Z005.datum911.exponent Elkies28.K28Z005.datum912.exponent Elkies28.K28Z005.datum913.exponent
    Elkies28.K28Z005.datum911.root Elkies28.K28Z005.datum912.root Elkies28.K28Z005.datum913.root
    53328 53329 53330
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum911 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum911 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum911 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum911 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum911 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum912 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum912 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum912 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum912 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum912 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum913 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum913 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum913 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum913 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum913 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53330, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142534) =
      [(53328, 2), (53329, 2), (53330, 2)])

/-- Fully split scalar CSR row 142535, above 659101. -/
theorem row_142535 : ordinaryPi (FullData.A.row (142535 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 659101) := ⟨Elkies28.K28Z005.datum916.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142535 : Fin 149155) 659101
    Elkies28.K28Z005.datum916.translatedRoot Elkies28.K28Z005.datum917.translatedRoot Elkies28.K28Z005.datum918.translatedRoot
    Elkies28.K28Z005.datum916.exponent Elkies28.K28Z005.datum917.exponent Elkies28.K28Z005.datum918.exponent
    Elkies28.K28Z005.datum916.root Elkies28.K28Z005.datum917.root Elkies28.K28Z005.datum918.root
    53333 53334 53335
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum916 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum916 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum916 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum916 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum916 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum917 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum917 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum917 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53334, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum918 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum918 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum918 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53335, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142535) =
      [(53333, 2), (53334, 2), (53335, 2)])

/-- Fully split scalar CSR row 142536, above 659327. -/
theorem row_142536 : ordinaryPi (FullData.A.row (142536 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 659327) := ⟨Elkies28.K28Z005.datum926.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142536 : Fin 149155) 659327
    Elkies28.K28Z005.datum926.translatedRoot Elkies28.K28Z005.datum927.translatedRoot Elkies28.K28Z005.datum928.translatedRoot
    Elkies28.K28Z005.datum926.exponent Elkies28.K28Z005.datum927.exponent Elkies28.K28Z005.datum928.exponent
    Elkies28.K28Z005.datum926.root Elkies28.K28Z005.datum927.root Elkies28.K28Z005.datum928.root
    53343 53344 53345
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum926 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum926 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum926 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum926 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum926 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum927 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum927 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum927 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum927 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum927 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53344, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum928 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum928 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum928 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum928 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum928 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53345, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142536) =
      [(53343, 2), (53344, 2), (53345, 2)])

/-- Fully split scalar CSR row 142537, above 659419. -/
theorem row_142537 : ordinaryPi (FullData.A.row (142537 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 659419) := ⟨Elkies28.K28Z005.datum931.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142537 : Fin 149155) 659419
    Elkies28.K28Z005.datum931.translatedRoot Elkies28.K28Z005.datum932.translatedRoot Elkies28.K28Z005.datum933.translatedRoot
    Elkies28.K28Z005.datum931.exponent Elkies28.K28Z005.datum932.exponent Elkies28.K28Z005.datum933.exponent
    Elkies28.K28Z005.datum931.root Elkies28.K28Z005.datum932.root Elkies28.K28Z005.datum933.root
    53348 53349 53350
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum931 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum931 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum931 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum932 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum932 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum932 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum932 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum932 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53349, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum933 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum933 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum933 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum933 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum933 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53350, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142537) =
      [(53348, 2), (53349, 2), (53350, 2)])

/-- Fully split scalar CSR row 142538, above 659437. -/
theorem row_142538 : ordinaryPi (FullData.A.row (142538 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 659437) := ⟨Elkies28.K28Z005.datum935.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142538 : Fin 149155) 659437
    Elkies28.K28Z005.datum935.translatedRoot Elkies28.K28Z005.datum936.translatedRoot Elkies28.K28Z005.datum937.translatedRoot
    Elkies28.K28Z005.datum935.exponent Elkies28.K28Z005.datum936.exponent Elkies28.K28Z005.datum937.exponent
    Elkies28.K28Z005.datum935.root Elkies28.K28Z005.datum936.root Elkies28.K28Z005.datum937.root
    53352 53353 53354
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum935 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum935 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum935 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum935 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum935 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum936 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum936 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum936 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum936 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum936 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum937 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum937 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum937 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum937 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum937 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53354, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142538) =
      [(53352, 2), (53353, 2), (53354, 2)])

/-- Fully split scalar CSR row 142539, above 659521. -/
theorem row_142539 : ordinaryPi (FullData.A.row (142539 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 659521) := ⟨Elkies28.K28Z005.datum941.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142539 : Fin 149155) 659521
    Elkies28.K28Z005.datum941.translatedRoot Elkies28.K28Z005.datum942.translatedRoot Elkies28.K28Z005.datum943.translatedRoot
    Elkies28.K28Z005.datum941.exponent Elkies28.K28Z005.datum942.exponent Elkies28.K28Z005.datum943.exponent
    Elkies28.K28Z005.datum941.root Elkies28.K28Z005.datum942.root Elkies28.K28Z005.datum943.root
    53358 53359 53360
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum941 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum941 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum941 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum942 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum942 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum942 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum943 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum943 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum943 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53360, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142539) =
      [(53358, 2), (53359, 2), (53360, 2)])

/-- Fully split scalar CSR row 142540, above 659539. -/
theorem row_142540 : ordinaryPi (FullData.A.row (142540 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 659539) := ⟨Elkies28.K28Z005.datum945.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142540 : Fin 149155) 659539
    Elkies28.K28Z005.datum945.translatedRoot Elkies28.K28Z005.datum946.translatedRoot Elkies28.K28Z005.datum947.translatedRoot
    Elkies28.K28Z005.datum945.exponent Elkies28.K28Z005.datum946.exponent Elkies28.K28Z005.datum947.exponent
    Elkies28.K28Z005.datum945.root Elkies28.K28Z005.datum946.root Elkies28.K28Z005.datum947.root
    53362 53363 53364
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum945 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum945 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum945 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum945 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum945 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum946 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum946 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum946 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum946 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum946 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum947 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum947 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum947 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum947 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum947 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53364, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142540) =
      [(53362, 2), (53363, 2), (53364, 2)])

/-- Fully split scalar CSR row 142541, above 659783. -/
theorem row_142541 : ordinaryPi (FullData.A.row (142541 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 659783) := ⟨Elkies28.K28Z005.datum963.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142541 : Fin 149155) 659783
    Elkies28.K28Z005.datum963.translatedRoot Elkies28.K28Z005.datum964.translatedRoot Elkies28.K28Z005.datum965.translatedRoot
    Elkies28.K28Z005.datum963.exponent Elkies28.K28Z005.datum964.exponent Elkies28.K28Z005.datum965.exponent
    Elkies28.K28Z005.datum963.root Elkies28.K28Z005.datum964.root Elkies28.K28Z005.datum965.root
    53380 53381 53382
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum963 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum963 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum963 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum964 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum964 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum964 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum964 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum964 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum965 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum965 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum965 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum965 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum965 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53382, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142541) =
      [(53380, 2), (53381, 2), (53382, 2)])

/-- Fully split scalar CSR row 142542, above 659947. -/
theorem row_142542 : ordinaryPi (FullData.A.row (142542 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 659947) := ⟨Elkies28.K28Z005.datum973.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142542 : Fin 149155) 659947
    Elkies28.K28Z005.datum973.translatedRoot Elkies28.K28Z005.datum974.translatedRoot Elkies28.K28Z005.datum975.translatedRoot
    Elkies28.K28Z005.datum973.exponent Elkies28.K28Z005.datum974.exponent Elkies28.K28Z005.datum975.exponent
    Elkies28.K28Z005.datum973.root Elkies28.K28Z005.datum974.root Elkies28.K28Z005.datum975.root
    53390 53391 53392
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum973 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum973 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum973 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum973 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum973 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum974 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum974 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum974 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum974 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum974 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum975 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum975 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum975 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum975 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum975 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53392, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142542) =
      [(53390, 2), (53391, 2), (53392, 2)])

/-- Fully split scalar CSR row 142543, above 659951. -/
theorem row_142543 : ordinaryPi (FullData.A.row (142543 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 659951) := ⟨Elkies28.K28Z005.datum976.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142543 : Fin 149155) 659951
    Elkies28.K28Z005.datum976.translatedRoot Elkies28.K28Z005.datum977.translatedRoot Elkies28.K28Z005.datum978.translatedRoot
    Elkies28.K28Z005.datum976.exponent Elkies28.K28Z005.datum977.exponent Elkies28.K28Z005.datum978.exponent
    Elkies28.K28Z005.datum976.root Elkies28.K28Z005.datum977.root Elkies28.K28Z005.datum978.root
    53393 53394 53395
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum976 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum976 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum976 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum976 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum976 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum977 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum977 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum977 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum978 ∈ Elkies28.K28C266.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum978 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum978 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53395, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142543) =
      [(53393, 2), (53394, 2), (53395, 2)])

/-- Fully split scalar CSR row 142544, above 660073. -/
theorem row_142544 : ordinaryPi (FullData.A.row (142544 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 660073) := ⟨Elkies28.K28Z005.datum987.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142544 : Fin 149155) 660073
    Elkies28.K28Z005.datum987.translatedRoot Elkies28.K28Z005.datum988.translatedRoot Elkies28.K28Z005.datum989.translatedRoot
    Elkies28.K28Z005.datum987.exponent Elkies28.K28Z005.datum988.exponent Elkies28.K28Z005.datum989.exponent
    Elkies28.K28Z005.datum987.root Elkies28.K28Z005.datum988.root Elkies28.K28Z005.datum989.root
    53404 53405 53406
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum987 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum987 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum987 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum988 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum988 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum988 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum988 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum988 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum989 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum989 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum989 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum989 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum989 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53406, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142544) =
      [(53404, 2), (53405, 2), (53406, 2)])

/-- Fully split scalar CSR row 142545, above 660241. -/
theorem row_142545 : ordinaryPi (FullData.A.row (142545 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 660241) := ⟨Elkies28.K28Z005.datum998.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142545 : Fin 149155) 660241
    Elkies28.K28Z005.datum998.translatedRoot Elkies28.K28Z005.datum999.translatedRoot Elkies28.K28Z006.datum000.translatedRoot
    Elkies28.K28Z005.datum998.exponent Elkies28.K28Z005.datum999.exponent Elkies28.K28Z006.datum000.exponent
    Elkies28.K28Z005.datum998.root Elkies28.K28Z005.datum999.root Elkies28.K28Z006.datum000.root
    53415 53416 53417
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum998 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum998 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum998 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum999 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum999 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum999 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum000 ∈ Elkies28.K28C267.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum000 ∈ Elkies28.K28T00N033.rawData := by
        rw [Elkies28.K28T00N033.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum000 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z006.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨53417, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142545) =
      [(53415, 2), (53416, 2), (53417, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
