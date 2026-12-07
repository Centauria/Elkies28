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
/-- Fully split scalar CSR row 141946, above 609527. -/
theorem row_141946 : ordinaryPi (FullData.A.row (141946 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 609527) := ⟨Elkies28.K28Z002.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141946 : Fin 149155) 609527
    Elkies28.K28Z002.datum304.translatedRoot Elkies28.K28Z002.datum305.translatedRoot Elkies28.K28Z002.datum306.translatedRoot
    Elkies28.K28Z002.datum304.exponent Elkies28.K28Z002.datum305.exponent Elkies28.K28Z002.datum306.exponent
    Elkies28.K28Z002.datum304.root Elkies28.K28Z002.datum305.root Elkies28.K28Z002.datum306.root
    49721 49722 49723
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum304 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum304 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum304 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum305 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum305 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum305 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum306 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum306 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum306 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49723, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141946) =
      [(49721, 2), (49722, 2), (49723, 2)])

/-- Fully split scalar CSR row 141947, above 609593. -/
theorem row_141947 : ordinaryPi (FullData.A.row (141947 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 609593) := ⟨Elkies28.K28Z002.datum308.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141947 : Fin 149155) 609593
    Elkies28.K28Z002.datum308.translatedRoot Elkies28.K28Z002.datum309.translatedRoot Elkies28.K28Z002.datum310.translatedRoot
    Elkies28.K28Z002.datum308.exponent Elkies28.K28Z002.datum309.exponent Elkies28.K28Z002.datum310.exponent
    Elkies28.K28Z002.datum308.root Elkies28.K28Z002.datum309.root Elkies28.K28Z002.datum310.root
    49725 49726 49727
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum308 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum308 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum308 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum309 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum309 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum309 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum310 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum310 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum310 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49727, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141947) =
      [(49725, 2), (49726, 2), (49727, 2)])

/-- Fully split scalar CSR row 141948, above 609617. -/
theorem row_141948 : ordinaryPi (FullData.A.row (141948 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 609617) := ⟨Elkies28.K28Z002.datum313.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141948 : Fin 149155) 609617
    Elkies28.K28Z002.datum313.translatedRoot Elkies28.K28Z002.datum314.translatedRoot Elkies28.K28Z002.datum315.translatedRoot
    Elkies28.K28Z002.datum313.exponent Elkies28.K28Z002.datum314.exponent Elkies28.K28Z002.datum315.exponent
    Elkies28.K28Z002.datum313.root Elkies28.K28Z002.datum314.root Elkies28.K28Z002.datum315.root
    49730 49731 49732
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum313 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum313 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum313 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum314 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum314 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum314 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum315 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum315 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum315 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49732, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141948) =
      [(49730, 2), (49731, 2), (49732, 2)])

/-- Fully split scalar CSR row 141949, above 609673. -/
theorem row_141949 : ordinaryPi (FullData.A.row (141949 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 609673) := ⟨Elkies28.K28Z002.datum318.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141949 : Fin 149155) 609673
    Elkies28.K28Z002.datum318.translatedRoot Elkies28.K28Z002.datum319.translatedRoot Elkies28.K28Z002.datum320.translatedRoot
    Elkies28.K28Z002.datum318.exponent Elkies28.K28Z002.datum319.exponent Elkies28.K28Z002.datum320.exponent
    Elkies28.K28Z002.datum318.root Elkies28.K28Z002.datum319.root Elkies28.K28Z002.datum320.root
    49735 49736 49737
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum318 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum318 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum318 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum319 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum319 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum319 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum320 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum320 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum320 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49737, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141949) =
      [(49735, 2), (49736, 2), (49737, 2)])

/-- Fully split scalar CSR row 141950, above 609683. -/
theorem row_141950 : ordinaryPi (FullData.A.row (141950 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 609683) := ⟨Elkies28.K28Z002.datum321.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141950 : Fin 149155) 609683
    Elkies28.K28Z002.datum321.translatedRoot Elkies28.K28Z002.datum322.translatedRoot Elkies28.K28Z002.datum323.translatedRoot
    Elkies28.K28Z002.datum321.exponent Elkies28.K28Z002.datum322.exponent Elkies28.K28Z002.datum323.exponent
    Elkies28.K28Z002.datum321.root Elkies28.K28Z002.datum322.root Elkies28.K28Z002.datum323.root
    49738 49739 49740
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum321 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum321 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum321 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum322 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum322 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum322 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum323 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum323 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum323 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49740, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141950) =
      [(49738, 2), (49739, 2), (49740, 2)])

/-- Fully split scalar CSR row 141951, above 609743. -/
theorem row_141951 : ordinaryPi (FullData.A.row (141951 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 609743) := ⟨Elkies28.K28Z002.datum325.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141951 : Fin 149155) 609743
    Elkies28.K28Z002.datum325.translatedRoot Elkies28.K28Z002.datum326.translatedRoot Elkies28.K28Z002.datum327.translatedRoot
    Elkies28.K28Z002.datum325.exponent Elkies28.K28Z002.datum326.exponent Elkies28.K28Z002.datum327.exponent
    Elkies28.K28Z002.datum325.root Elkies28.K28Z002.datum326.root Elkies28.K28Z002.datum327.root
    49742 49743 49744
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum325 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum325 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum325 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum326 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum326 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum326 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum327 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum327 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum327 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49744, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141951) =
      [(49742, 2), (49743, 2), (49744, 2)])

/-- Fully split scalar CSR row 141952, above 609781. -/
theorem row_141952 : ordinaryPi (FullData.A.row (141952 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 609781) := ⟨Elkies28.K28Z002.datum330.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141952 : Fin 149155) 609781
    Elkies28.K28Z002.datum330.translatedRoot Elkies28.K28Z002.datum331.translatedRoot Elkies28.K28Z002.datum332.translatedRoot
    Elkies28.K28Z002.datum330.exponent Elkies28.K28Z002.datum331.exponent Elkies28.K28Z002.datum332.exponent
    Elkies28.K28Z002.datum330.root Elkies28.K28Z002.datum331.root Elkies28.K28Z002.datum332.root
    49747 49748 49749
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum330 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum330 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum330 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum331 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum331 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum331 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum332 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum332 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum332 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49749, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141952) =
      [(49747, 2), (49748, 2), (49749, 2)])

/-- Fully split scalar CSR row 141953, above 609809. -/
theorem row_141953 : ordinaryPi (FullData.A.row (141953 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 609809) := ⟨Elkies28.K28Z002.datum334.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141953 : Fin 149155) 609809
    Elkies28.K28Z002.datum334.translatedRoot Elkies28.K28Z002.datum335.translatedRoot Elkies28.K28Z002.datum336.translatedRoot
    Elkies28.K28Z002.datum334.exponent Elkies28.K28Z002.datum335.exponent Elkies28.K28Z002.datum336.exponent
    Elkies28.K28Z002.datum334.root Elkies28.K28Z002.datum335.root Elkies28.K28Z002.datum336.root
    49751 49752 49753
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum334 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum334 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum334 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum335 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum335 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum335 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum336 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum336 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum336 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49753, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141953) =
      [(49751, 2), (49752, 2), (49753, 2)])

/-- Fully split scalar CSR row 141954, above 609913. -/
theorem row_141954 : ordinaryPi (FullData.A.row (141954 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 609913) := ⟨Elkies28.K28Z002.datum341.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141954 : Fin 149155) 609913
    Elkies28.K28Z002.datum341.translatedRoot Elkies28.K28Z002.datum342.translatedRoot Elkies28.K28Z002.datum343.translatedRoot
    Elkies28.K28Z002.datum341.exponent Elkies28.K28Z002.datum342.exponent Elkies28.K28Z002.datum343.exponent
    Elkies28.K28Z002.datum341.root Elkies28.K28Z002.datum342.root Elkies28.K28Z002.datum343.root
    49758 49759 49760
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum341 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum341 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum341 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum342 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum342 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum342 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49759, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum343 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum343 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum343 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49760, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141954) =
      [(49758, 2), (49759, 2), (49760, 2)])

/-- Fully split scalar CSR row 141955, above 609929. -/
theorem row_141955 : ordinaryPi (FullData.A.row (141955 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 609929) := ⟨Elkies28.K28Z002.datum345.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141955 : Fin 149155) 609929
    Elkies28.K28Z002.datum345.translatedRoot Elkies28.K28Z002.datum346.translatedRoot Elkies28.K28Z002.datum347.translatedRoot
    Elkies28.K28Z002.datum345.exponent Elkies28.K28Z002.datum346.exponent Elkies28.K28Z002.datum347.exponent
    Elkies28.K28Z002.datum345.root Elkies28.K28Z002.datum346.root Elkies28.K28Z002.datum347.root
    49762 49763 49764
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum345 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum345 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum345 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum346 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum346 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum346 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum347 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum347 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum347 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49764, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141955) =
      [(49762, 2), (49763, 2), (49764, 2)])

/-- Fully split scalar CSR row 141956, above 610081. -/
theorem row_141956 : ordinaryPi (FullData.A.row (141956 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 610081) := ⟨Elkies28.K28Z002.datum353.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141956 : Fin 149155) 610081
    Elkies28.K28Z002.datum353.translatedRoot Elkies28.K28Z002.datum354.translatedRoot Elkies28.K28Z002.datum355.translatedRoot
    Elkies28.K28Z002.datum353.exponent Elkies28.K28Z002.datum354.exponent Elkies28.K28Z002.datum355.exponent
    Elkies28.K28Z002.datum353.root Elkies28.K28Z002.datum354.root Elkies28.K28Z002.datum355.root
    49770 49771 49772
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum353 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum353 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum353 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum354 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum354 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum354 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49771, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum355 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum355 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum355 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49772, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141956) =
      [(49770, 2), (49771, 2), (49772, 2)])

/-- Fully split scalar CSR row 141957, above 610163. -/
theorem row_141957 : ordinaryPi (FullData.A.row (141957 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 610163) := ⟨Elkies28.K28Z002.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141957 : Fin 149155) 610163
    Elkies28.K28Z002.datum356.translatedRoot Elkies28.K28Z002.datum357.translatedRoot Elkies28.K28Z002.datum358.translatedRoot
    Elkies28.K28Z002.datum356.exponent Elkies28.K28Z002.datum357.exponent Elkies28.K28Z002.datum358.exponent
    Elkies28.K28Z002.datum356.root Elkies28.K28Z002.datum357.root Elkies28.K28Z002.datum358.root
    49773 49774 49775
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum356 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum356 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum356 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum357 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum357 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum357 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum358 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum358 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum358 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49775, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141957) =
      [(49773, 2), (49774, 2), (49775, 2)])

/-- Fully split scalar CSR row 141958, above 610219. -/
theorem row_141958 : ordinaryPi (FullData.A.row (141958 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 610219) := ⟨Elkies28.K28Z002.datum361.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141958 : Fin 149155) 610219
    Elkies28.K28Z002.datum361.translatedRoot Elkies28.K28Z002.datum362.translatedRoot Elkies28.K28Z002.datum363.translatedRoot
    Elkies28.K28Z002.datum361.exponent Elkies28.K28Z002.datum362.exponent Elkies28.K28Z002.datum363.exponent
    Elkies28.K28Z002.datum361.root Elkies28.K28Z002.datum362.root Elkies28.K28Z002.datum363.root
    49778 49779 49780
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum361 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum361 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum361 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum362 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum362 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum362 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum363 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum363 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum363 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49780, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141958) =
      [(49778, 2), (49779, 2), (49780, 2)])

/-- Fully split scalar CSR row 141959, above 610279. -/
theorem row_141959 : ordinaryPi (FullData.A.row (141959 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 610279) := ⟨Elkies28.K28Z002.datum365.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141959 : Fin 149155) 610279
    Elkies28.K28Z002.datum365.translatedRoot Elkies28.K28Z002.datum366.translatedRoot Elkies28.K28Z002.datum367.translatedRoot
    Elkies28.K28Z002.datum365.exponent Elkies28.K28Z002.datum366.exponent Elkies28.K28Z002.datum367.exponent
    Elkies28.K28Z002.datum365.root Elkies28.K28Z002.datum366.root Elkies28.K28Z002.datum367.root
    49782 49783 49784
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum365 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum365 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum365 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum366 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum366 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum366 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49783, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum367 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum367 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum367 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49784, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141959) =
      [(49782, 2), (49783, 2), (49784, 2)])

/-- Fully split scalar CSR row 141960, above 610439. -/
theorem row_141960 : ordinaryPi (FullData.A.row (141960 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 610439) := ⟨Elkies28.K28Z002.datum375.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141960 : Fin 149155) 610439
    Elkies28.K28Z002.datum375.translatedRoot Elkies28.K28Z002.datum376.translatedRoot Elkies28.K28Z002.datum377.translatedRoot
    Elkies28.K28Z002.datum375.exponent Elkies28.K28Z002.datum376.exponent Elkies28.K28Z002.datum377.exponent
    Elkies28.K28Z002.datum375.root Elkies28.K28Z002.datum376.root Elkies28.K28Z002.datum377.root
    49792 49793 49794
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum375 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum375 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum375 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum376 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum376 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum376 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum377 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum377 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum377 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49794, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141960) =
      [(49792, 2), (49793, 2), (49794, 2)])

/-- Fully split scalar CSR row 141961, above 610469. -/
theorem row_141961 : ordinaryPi (FullData.A.row (141961 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 610469) := ⟨Elkies28.K28Z002.datum379.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141961 : Fin 149155) 610469
    Elkies28.K28Z002.datum379.translatedRoot Elkies28.K28Z002.datum380.translatedRoot Elkies28.K28Z002.datum381.translatedRoot
    Elkies28.K28Z002.datum379.exponent Elkies28.K28Z002.datum380.exponent Elkies28.K28Z002.datum381.exponent
    Elkies28.K28Z002.datum379.root Elkies28.K28Z002.datum380.root Elkies28.K28Z002.datum381.root
    49796 49797 49798
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum379 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum379 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum379 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum380 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum380 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum380 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum381 ∈ Elkies28.K28C248.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum381 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum381 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49798, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141961) =
      [(49796, 2), (49797, 2), (49798, 2)])

/-- Fully split scalar CSR row 141962, above 610583. -/
theorem row_141962 : ordinaryPi (FullData.A.row (141962 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 610583) := ⟨Elkies28.K28Z002.datum385.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141962 : Fin 149155) 610583
    Elkies28.K28Z002.datum385.translatedRoot Elkies28.K28Z002.datum386.translatedRoot Elkies28.K28Z002.datum387.translatedRoot
    Elkies28.K28Z002.datum385.exponent Elkies28.K28Z002.datum386.exponent Elkies28.K28Z002.datum387.exponent
    Elkies28.K28Z002.datum385.root Elkies28.K28Z002.datum386.root Elkies28.K28Z002.datum387.root
    49802 49803 49804
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum385 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum385 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum385 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum386 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum386 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum386 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum387 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum387 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum387 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49804, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141962) =
      [(49802, 2), (49803, 2), (49804, 2)])

/-- Fully split scalar CSR row 141963, above 610619. -/
theorem row_141963 : ordinaryPi (FullData.A.row (141963 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 610619) := ⟨Elkies28.K28Z002.datum388.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141963 : Fin 149155) 610619
    Elkies28.K28Z002.datum388.translatedRoot Elkies28.K28Z002.datum389.translatedRoot Elkies28.K28Z002.datum390.translatedRoot
    Elkies28.K28Z002.datum388.exponent Elkies28.K28Z002.datum389.exponent Elkies28.K28Z002.datum390.exponent
    Elkies28.K28Z002.datum388.root Elkies28.K28Z002.datum389.root Elkies28.K28Z002.datum390.root
    49805 49806 49807
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum388 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum388 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum388 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum389 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum389 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum389 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum390 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum390 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum390 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49807, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141963) =
      [(49805, 2), (49806, 2), (49807, 2)])

/-- Fully split scalar CSR row 141964, above 610651. -/
theorem row_141964 : ordinaryPi (FullData.A.row (141964 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 610651) := ⟨Elkies28.K28Z002.datum391.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141964 : Fin 149155) 610651
    Elkies28.K28Z002.datum391.translatedRoot Elkies28.K28Z002.datum392.translatedRoot Elkies28.K28Z002.datum393.translatedRoot
    Elkies28.K28Z002.datum391.exponent Elkies28.K28Z002.datum392.exponent Elkies28.K28Z002.datum393.exponent
    Elkies28.K28Z002.datum391.root Elkies28.K28Z002.datum392.root Elkies28.K28Z002.datum393.root
    49808 49809 49810
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum391 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum391 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum391 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum392 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum392 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum392 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum393 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum393 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum393 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49810, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141964) =
      [(49808, 2), (49809, 2), (49810, 2)])

/-- Fully split scalar CSR row 141965, above 610661. -/
theorem row_141965 : ordinaryPi (FullData.A.row (141965 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 610661) := ⟨Elkies28.K28Z002.datum394.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141965 : Fin 149155) 610661
    Elkies28.K28Z002.datum394.translatedRoot Elkies28.K28Z002.datum395.translatedRoot Elkies28.K28Z002.datum396.translatedRoot
    Elkies28.K28Z002.datum394.exponent Elkies28.K28Z002.datum395.exponent Elkies28.K28Z002.datum396.exponent
    Elkies28.K28Z002.datum394.root Elkies28.K28Z002.datum395.root Elkies28.K28Z002.datum396.root
    49811 49812 49813
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum394 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum394 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum394 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum395 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum395 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum395 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49812, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum396 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum396 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum396 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49813, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141965) =
      [(49811, 2), (49812, 2), (49813, 2)])

/-- Fully split scalar CSR row 141966, above 610787. -/
theorem row_141966 : ordinaryPi (FullData.A.row (141966 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 610787) := ⟨Elkies28.K28Z002.datum404.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141966 : Fin 149155) 610787
    Elkies28.K28Z002.datum404.translatedRoot Elkies28.K28Z002.datum405.translatedRoot Elkies28.K28Z002.datum406.translatedRoot
    Elkies28.K28Z002.datum404.exponent Elkies28.K28Z002.datum405.exponent Elkies28.K28Z002.datum406.exponent
    Elkies28.K28Z002.datum404.root Elkies28.K28Z002.datum405.root Elkies28.K28Z002.datum406.root
    49821 49822 49823
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum404 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum404 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum404 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum404 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum404 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum405 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum405 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum405 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum405 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum405 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum406 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum406 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum406 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum406 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum406 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49823, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141966) =
      [(49821, 2), (49822, 2), (49823, 2)])

/-- Fully split scalar CSR row 141967, above 610837. -/
theorem row_141967 : ordinaryPi (FullData.A.row (141967 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 610837) := ⟨Elkies28.K28Z002.datum409.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141967 : Fin 149155) 610837
    Elkies28.K28Z002.datum409.translatedRoot Elkies28.K28Z002.datum410.translatedRoot Elkies28.K28Z002.datum411.translatedRoot
    Elkies28.K28Z002.datum409.exponent Elkies28.K28Z002.datum410.exponent Elkies28.K28Z002.datum411.exponent
    Elkies28.K28Z002.datum409.root Elkies28.K28Z002.datum410.root Elkies28.K28Z002.datum411.root
    49826 49827 49828
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum409 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum409 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum409 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum409 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum409 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum410 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum410 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum410 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum411 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum411 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum411 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49828, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141967) =
      [(49826, 2), (49827, 2), (49828, 2)])

/-- Fully split scalar CSR row 141968, above 610879. -/
theorem row_141968 : ordinaryPi (FullData.A.row (141968 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 610879) := ⟨Elkies28.K28Z002.datum415.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141968 : Fin 149155) 610879
    Elkies28.K28Z002.datum415.translatedRoot Elkies28.K28Z002.datum416.translatedRoot Elkies28.K28Z002.datum417.translatedRoot
    Elkies28.K28Z002.datum415.exponent Elkies28.K28Z002.datum416.exponent Elkies28.K28Z002.datum417.exponent
    Elkies28.K28Z002.datum415.root Elkies28.K28Z002.datum416.root Elkies28.K28Z002.datum417.root
    49832 49833 49834
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum415 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum415 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum415 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum415 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum415 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum416 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum416 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum416 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum417 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum417 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum417 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49834, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141968) =
      [(49832, 2), (49833, 2), (49834, 2)])

/-- Fully split scalar CSR row 141969, above 611411. -/
theorem row_141969 : ordinaryPi (FullData.A.row (141969 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 611411) := ⟨Elkies28.K28Z002.datum437.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141969 : Fin 149155) 611411
    Elkies28.K28Z002.datum437.translatedRoot Elkies28.K28Z002.datum438.translatedRoot Elkies28.K28Z002.datum439.translatedRoot
    Elkies28.K28Z002.datum437.exponent Elkies28.K28Z002.datum438.exponent Elkies28.K28Z002.datum439.exponent
    Elkies28.K28Z002.datum437.root Elkies28.K28Z002.datum438.root Elkies28.K28Z002.datum439.root
    49854 49855 49856
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum437 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum437 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum437 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum437 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum437 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum438 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum438 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum438 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum438 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum438 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49855, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum439 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum439 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum439 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum439 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum439 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49856, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141969) =
      [(49854, 2), (49855, 2), (49856, 2)])

/-- Fully split scalar CSR row 141970, above 611453. -/
theorem row_141970 : ordinaryPi (FullData.A.row (141970 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 611453) := ⟨Elkies28.K28Z002.datum442.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141970 : Fin 149155) 611453
    Elkies28.K28Z002.datum442.translatedRoot Elkies28.K28Z002.datum443.translatedRoot Elkies28.K28Z002.datum444.translatedRoot
    Elkies28.K28Z002.datum442.exponent Elkies28.K28Z002.datum443.exponent Elkies28.K28Z002.datum444.exponent
    Elkies28.K28Z002.datum442.root Elkies28.K28Z002.datum443.root Elkies28.K28Z002.datum444.root
    49859 49860 49861
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum442 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum442 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum442 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum443 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum443 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum443 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum443 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum443 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum444 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum444 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum444 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum444 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum444 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49861, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141970) =
      [(49859, 2), (49860, 2), (49861, 2)])

/-- Fully split scalar CSR row 141971, above 611551. -/
theorem row_141971 : ordinaryPi (FullData.A.row (141971 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 611551) := ⟨Elkies28.K28Z002.datum450.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141971 : Fin 149155) 611551
    Elkies28.K28Z002.datum450.translatedRoot Elkies28.K28Z002.datum451.translatedRoot Elkies28.K28Z002.datum452.translatedRoot
    Elkies28.K28Z002.datum450.exponent Elkies28.K28Z002.datum451.exponent Elkies28.K28Z002.datum452.exponent
    Elkies28.K28Z002.datum450.root Elkies28.K28Z002.datum451.root Elkies28.K28Z002.datum452.root
    49867 49868 49869
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum450 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum450 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum450 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum450 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum450 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum451 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum451 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum451 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum451 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum451 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum452 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum452 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum452 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49869, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141971) =
      [(49867, 2), (49868, 2), (49869, 2)])

/-- Fully split scalar CSR row 141972, above 611557. -/
theorem row_141972 : ordinaryPi (FullData.A.row (141972 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 611557) := ⟨Elkies28.K28Z002.datum453.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141972 : Fin 149155) 611557
    Elkies28.K28Z002.datum453.translatedRoot Elkies28.K28Z002.datum454.translatedRoot Elkies28.K28Z002.datum455.translatedRoot
    Elkies28.K28Z002.datum453.exponent Elkies28.K28Z002.datum454.exponent Elkies28.K28Z002.datum455.exponent
    Elkies28.K28Z002.datum453.root Elkies28.K28Z002.datum454.root Elkies28.K28Z002.datum455.root
    49870 49871 49872
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum453 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum453 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum453 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum453 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum453 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49870, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum454 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum454 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum454 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum454 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum454 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49871, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum455 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum455 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum455 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum455 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum455 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49872, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141972) =
      [(49870, 2), (49871, 2), (49872, 2)])

/-- Fully split scalar CSR row 141973, above 611729. -/
theorem row_141973 : ordinaryPi (FullData.A.row (141973 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 611729) := ⟨Elkies28.K28Z002.datum462.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141973 : Fin 149155) 611729
    Elkies28.K28Z002.datum462.translatedRoot Elkies28.K28Z002.datum463.translatedRoot Elkies28.K28Z002.datum464.translatedRoot
    Elkies28.K28Z002.datum462.exponent Elkies28.K28Z002.datum463.exponent Elkies28.K28Z002.datum464.exponent
    Elkies28.K28Z002.datum462.root Elkies28.K28Z002.datum463.root Elkies28.K28Z002.datum464.root
    49879 49880 49881
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum462 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum462 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum462 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum462 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum462 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum463 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum463 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum463 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum464 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum464 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum464 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum464 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum464 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49881, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141973) =
      [(49879, 2), (49880, 2), (49881, 2)])

/-- Fully split scalar CSR row 141974, above 611753. -/
theorem row_141974 : ordinaryPi (FullData.A.row (141974 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 611753) := ⟨Elkies28.K28Z002.datum465.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141974 : Fin 149155) 611753
    Elkies28.K28Z002.datum465.translatedRoot Elkies28.K28Z002.datum466.translatedRoot Elkies28.K28Z002.datum467.translatedRoot
    Elkies28.K28Z002.datum465.exponent Elkies28.K28Z002.datum466.exponent Elkies28.K28Z002.datum467.exponent
    Elkies28.K28Z002.datum465.root Elkies28.K28Z002.datum466.root Elkies28.K28Z002.datum467.root
    49882 49883 49884
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum465 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum465 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum465 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum465 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum465 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49882, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum466 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum466 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum466 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum466 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum466 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49883, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum467 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum467 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum467 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum467 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum467 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49884, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141974) =
      [(49882, 2), (49883, 2), (49884, 2)])

/-- Fully split scalar CSR row 141975, above 611803. -/
theorem row_141975 : ordinaryPi (FullData.A.row (141975 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 611803) := ⟨Elkies28.K28Z002.datum469.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141975 : Fin 149155) 611803
    Elkies28.K28Z002.datum469.translatedRoot Elkies28.K28Z002.datum470.translatedRoot Elkies28.K28Z002.datum471.translatedRoot
    Elkies28.K28Z002.datum469.exponent Elkies28.K28Z002.datum470.exponent Elkies28.K28Z002.datum471.exponent
    Elkies28.K28Z002.datum469.root Elkies28.K28Z002.datum470.root Elkies28.K28Z002.datum471.root
    49886 49887 49888
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum469 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum469 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum469 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum469 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum469 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49886, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum470 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum470 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum470 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum471 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum471 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum471 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum471 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum471 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49888, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141975) =
      [(49886, 2), (49887, 2), (49888, 2)])

/-- Fully split scalar CSR row 141976, above 611827. -/
theorem row_141976 : ordinaryPi (FullData.A.row (141976 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 611827) := ⟨Elkies28.K28Z002.datum472.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141976 : Fin 149155) 611827
    Elkies28.K28Z002.datum472.translatedRoot Elkies28.K28Z002.datum473.translatedRoot Elkies28.K28Z002.datum474.translatedRoot
    Elkies28.K28Z002.datum472.exponent Elkies28.K28Z002.datum473.exponent Elkies28.K28Z002.datum474.exponent
    Elkies28.K28Z002.datum472.root Elkies28.K28Z002.datum473.root Elkies28.K28Z002.datum474.root
    49889 49890 49891
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum472 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum472 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum472 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum473 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum473 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum473 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum473 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum473 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum474 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum474 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum474 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49891, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141976) =
      [(49889, 2), (49890, 2), (49891, 2)])

/-- Fully split scalar CSR row 141977, above 611887. -/
theorem row_141977 : ordinaryPi (FullData.A.row (141977 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 611887) := ⟨Elkies28.K28Z002.datum477.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141977 : Fin 149155) 611887
    Elkies28.K28Z002.datum477.translatedRoot Elkies28.K28Z002.datum478.translatedRoot Elkies28.K28Z002.datum479.translatedRoot
    Elkies28.K28Z002.datum477.exponent Elkies28.K28Z002.datum478.exponent Elkies28.K28Z002.datum479.exponent
    Elkies28.K28Z002.datum477.root Elkies28.K28Z002.datum478.root Elkies28.K28Z002.datum479.root
    49894 49895 49896
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum477 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum477 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum477 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum477 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum477 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum478 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum478 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum478 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum479 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum479 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum479 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49896, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141977) =
      [(49894, 2), (49895, 2), (49896, 2)])

/-- Fully split scalar CSR row 141978, above 611957. -/
theorem row_141978 : ordinaryPi (FullData.A.row (141978 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 611957) := ⟨Elkies28.K28Z002.datum483.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141978 : Fin 149155) 611957
    Elkies28.K28Z002.datum483.translatedRoot Elkies28.K28Z002.datum484.translatedRoot Elkies28.K28Z002.datum485.translatedRoot
    Elkies28.K28Z002.datum483.exponent Elkies28.K28Z002.datum484.exponent Elkies28.K28Z002.datum485.exponent
    Elkies28.K28Z002.datum483.root Elkies28.K28Z002.datum484.root Elkies28.K28Z002.datum485.root
    49900 49901 49902
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum483 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum483 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum483 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum483 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum483 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum484 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum484 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum484 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum484 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum484 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum485 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum485 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum485 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum485 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum485 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49902, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141978) =
      [(49900, 2), (49901, 2), (49902, 2)])

/-- Fully split scalar CSR row 141979, above 612023. -/
theorem row_141979 : ordinaryPi (FullData.A.row (141979 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 612023) := ⟨Elkies28.K28Z002.datum490.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141979 : Fin 149155) 612023
    Elkies28.K28Z002.datum490.translatedRoot Elkies28.K28Z002.datum491.translatedRoot Elkies28.K28Z002.datum492.translatedRoot
    Elkies28.K28Z002.datum490.exponent Elkies28.K28Z002.datum491.exponent Elkies28.K28Z002.datum492.exponent
    Elkies28.K28Z002.datum490.root Elkies28.K28Z002.datum491.root Elkies28.K28Z002.datum492.root
    49907 49908 49909
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum490 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum490 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum490 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum490 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum490 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49907, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum491 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum491 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum491 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum491 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum491 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum492 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum492 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum492 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49909, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141979) =
      [(49907, 2), (49908, 2), (49909, 2)])

/-- Fully split scalar CSR row 141980, above 612037. -/
theorem row_141980 : ordinaryPi (FullData.A.row (141980 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 612037) := ⟨Elkies28.K28Z002.datum493.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141980 : Fin 149155) 612037
    Elkies28.K28Z002.datum493.translatedRoot Elkies28.K28Z002.datum494.translatedRoot Elkies28.K28Z002.datum495.translatedRoot
    Elkies28.K28Z002.datum493.exponent Elkies28.K28Z002.datum494.exponent Elkies28.K28Z002.datum495.exponent
    Elkies28.K28Z002.datum493.root Elkies28.K28Z002.datum494.root Elkies28.K28Z002.datum495.root
    49910 49911 49912
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum493 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum493 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum493 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum493 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum493 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum494 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum494 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum494 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum494 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum494 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum495 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum495 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum495 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum495 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum495 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49912, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141980) =
      [(49910, 2), (49911, 2), (49912, 2)])

/-- Fully split scalar CSR row 141981, above 612113. -/
theorem row_141981 : ordinaryPi (FullData.A.row (141981 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 612113) := ⟨Elkies28.K28Z002.datum501.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141981 : Fin 149155) 612113
    Elkies28.K28Z002.datum501.translatedRoot Elkies28.K28Z002.datum502.translatedRoot Elkies28.K28Z002.datum503.translatedRoot
    Elkies28.K28Z002.datum501.exponent Elkies28.K28Z002.datum502.exponent Elkies28.K28Z002.datum503.exponent
    Elkies28.K28Z002.datum501.root Elkies28.K28Z002.datum502.root Elkies28.K28Z002.datum503.root
    49918 49919 49920
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum501 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum501 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum501 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum502 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum502 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum502 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum502 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum502 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49919, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum503 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum503 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum503 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum503 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum503 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49920, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141981) =
      [(49918, 2), (49919, 2), (49920, 2)])

/-- Fully split scalar CSR row 141982, above 612137. -/
theorem row_141982 : ordinaryPi (FullData.A.row (141982 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 612137) := ⟨Elkies28.K28Z002.datum505.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141982 : Fin 149155) 612137
    Elkies28.K28Z002.datum505.translatedRoot Elkies28.K28Z002.datum506.translatedRoot Elkies28.K28Z002.datum507.translatedRoot
    Elkies28.K28Z002.datum505.exponent Elkies28.K28Z002.datum506.exponent Elkies28.K28Z002.datum507.exponent
    Elkies28.K28Z002.datum505.root Elkies28.K28Z002.datum506.root Elkies28.K28Z002.datum507.root
    49922 49923 49924
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum505 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum505 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum505 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum506 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum506 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum506 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum507 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum507 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum507 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49924, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141982) =
      [(49922, 2), (49923, 2), (49924, 2)])

/-- Fully split scalar CSR row 141983, above 612217. -/
theorem row_141983 : ordinaryPi (FullData.A.row (141983 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 612217) := ⟨Elkies28.K28Z002.datum510.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141983 : Fin 149155) 612217
    Elkies28.K28Z002.datum510.translatedRoot Elkies28.K28Z002.datum511.translatedRoot Elkies28.K28Z002.datum512.translatedRoot
    Elkies28.K28Z002.datum510.exponent Elkies28.K28Z002.datum511.exponent Elkies28.K28Z002.datum512.exponent
    Elkies28.K28Z002.datum510.root Elkies28.K28Z002.datum511.root Elkies28.K28Z002.datum512.root
    49927 49928 49929
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum510 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum510 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum510 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum510 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum510 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum511 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum511 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum511 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum511 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum511 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum512 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum512 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum512 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49929, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141983) =
      [(49927, 2), (49928, 2), (49929, 2)])

/-- Fully split scalar CSR row 141984, above 612317. -/
theorem row_141984 : ordinaryPi (FullData.A.row (141984 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 612317) := ⟨Elkies28.K28Z002.datum517.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141984 : Fin 149155) 612317
    Elkies28.K28Z002.datum517.translatedRoot Elkies28.K28Z002.datum518.translatedRoot Elkies28.K28Z002.datum519.translatedRoot
    Elkies28.K28Z002.datum517.exponent Elkies28.K28Z002.datum518.exponent Elkies28.K28Z002.datum519.exponent
    Elkies28.K28Z002.datum517.root Elkies28.K28Z002.datum518.root Elkies28.K28Z002.datum519.root
    49934 49935 49936
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum517 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum517 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum517 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum518 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum518 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum518 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum518 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum518 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum519 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum519 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum519 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum519 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum519 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49936, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141984) =
      [(49934, 2), (49935, 2), (49936, 2)])

/-- Fully split scalar CSR row 141985, above 612377. -/
theorem row_141985 : ordinaryPi (FullData.A.row (141985 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 612377) := ⟨Elkies28.K28Z002.datum523.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141985 : Fin 149155) 612377
    Elkies28.K28Z002.datum523.translatedRoot Elkies28.K28Z002.datum524.translatedRoot Elkies28.K28Z002.datum525.translatedRoot
    Elkies28.K28Z002.datum523.exponent Elkies28.K28Z002.datum524.exponent Elkies28.K28Z002.datum525.exponent
    Elkies28.K28Z002.datum523.root Elkies28.K28Z002.datum524.root Elkies28.K28Z002.datum525.root
    49940 49941 49942
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum523 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum523 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum523 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum524 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum524 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum524 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum524 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum524 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49941, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum525 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum525 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum525 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum525 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum525 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49942, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141985) =
      [(49940, 2), (49941, 2), (49942, 2)])

/-- Fully split scalar CSR row 141986, above 612407. -/
theorem row_141986 : ordinaryPi (FullData.A.row (141986 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 612407) := ⟨Elkies28.K28Z002.datum528.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141986 : Fin 149155) 612407
    Elkies28.K28Z002.datum528.translatedRoot Elkies28.K28Z002.datum529.translatedRoot Elkies28.K28Z002.datum530.translatedRoot
    Elkies28.K28Z002.datum528.exponent Elkies28.K28Z002.datum529.exponent Elkies28.K28Z002.datum530.exponent
    Elkies28.K28Z002.datum528.root Elkies28.K28Z002.datum529.root Elkies28.K28Z002.datum530.root
    49945 49946 49947
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum528 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum528 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum528 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum529 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum529 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum529 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum530 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum530 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum530 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum530 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum530 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49947, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141986) =
      [(49945, 2), (49946, 2), (49947, 2)])

/-- Fully split scalar CSR row 141987, above 612553. -/
theorem row_141987 : ordinaryPi (FullData.A.row (141987 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 612553) := ⟨Elkies28.K28Z002.datum533.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141987 : Fin 149155) 612553
    Elkies28.K28Z002.datum533.translatedRoot Elkies28.K28Z002.datum534.translatedRoot Elkies28.K28Z002.datum535.translatedRoot
    Elkies28.K28Z002.datum533.exponent Elkies28.K28Z002.datum534.exponent Elkies28.K28Z002.datum535.exponent
    Elkies28.K28Z002.datum533.root Elkies28.K28Z002.datum534.root Elkies28.K28Z002.datum535.root
    49950 49951 49952
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum533 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum533 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum533 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum533 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum533 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum534 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum534 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum534 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum534 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum534 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum535 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum535 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum535 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum535 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum535 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49952, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141987) =
      [(49950, 2), (49951, 2), (49952, 2)])

/-- Fully split scalar CSR row 141988, above 612637. -/
theorem row_141988 : ordinaryPi (FullData.A.row (141988 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 612637) := ⟨Elkies28.K28Z002.datum537.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141988 : Fin 149155) 612637
    Elkies28.K28Z002.datum537.translatedRoot Elkies28.K28Z002.datum538.translatedRoot Elkies28.K28Z002.datum539.translatedRoot
    Elkies28.K28Z002.datum537.exponent Elkies28.K28Z002.datum538.exponent Elkies28.K28Z002.datum539.exponent
    Elkies28.K28Z002.datum537.root Elkies28.K28Z002.datum538.root Elkies28.K28Z002.datum539.root
    49954 49955 49956
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum537 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum537 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum537 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum538 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum538 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum538 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum539 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum539 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum539 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum539 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum539 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49956, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141988) =
      [(49954, 2), (49955, 2), (49956, 2)])

/-- Fully split scalar CSR row 141989, above 612649. -/
theorem row_141989 : ordinaryPi (FullData.A.row (141989 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 612649) := ⟨Elkies28.K28Z002.datum541.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141989 : Fin 149155) 612649
    Elkies28.K28Z002.datum541.translatedRoot Elkies28.K28Z002.datum542.translatedRoot Elkies28.K28Z002.datum543.translatedRoot
    Elkies28.K28Z002.datum541.exponent Elkies28.K28Z002.datum542.exponent Elkies28.K28Z002.datum543.exponent
    Elkies28.K28Z002.datum541.root Elkies28.K28Z002.datum542.root Elkies28.K28Z002.datum543.root
    49958 49959 49960
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum541 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum541 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum541 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum541 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum541 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum542 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum542 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum542 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum542 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum542 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum543 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum543 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum543 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum543 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum543 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49960, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141989) =
      [(49958, 2), (49959, 2), (49960, 2)])

/-- Fully split scalar CSR row 141990, above 612679. -/
theorem row_141990 : ordinaryPi (FullData.A.row (141990 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 612679) := ⟨Elkies28.K28Z002.datum545.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141990 : Fin 149155) 612679
    Elkies28.K28Z002.datum545.translatedRoot Elkies28.K28Z002.datum546.translatedRoot Elkies28.K28Z002.datum547.translatedRoot
    Elkies28.K28Z002.datum545.exponent Elkies28.K28Z002.datum546.exponent Elkies28.K28Z002.datum547.exponent
    Elkies28.K28Z002.datum545.root Elkies28.K28Z002.datum546.root Elkies28.K28Z002.datum547.root
    49962 49963 49964
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum545 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum545 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum545 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum545 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum545 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum546 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum546 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum546 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum547 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum547 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum547 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum547 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum547 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49964, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141990) =
      [(49962, 2), (49963, 2), (49964, 2)])

/-- Fully split scalar CSR row 141991, above 612719. -/
theorem row_141991 : ordinaryPi (FullData.A.row (141991 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 612719) := ⟨Elkies28.K28Z002.datum548.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141991 : Fin 149155) 612719
    Elkies28.K28Z002.datum548.translatedRoot Elkies28.K28Z002.datum549.translatedRoot Elkies28.K28Z002.datum550.translatedRoot
    Elkies28.K28Z002.datum548.exponent Elkies28.K28Z002.datum549.exponent Elkies28.K28Z002.datum550.exponent
    Elkies28.K28Z002.datum548.root Elkies28.K28Z002.datum549.root Elkies28.K28Z002.datum550.root
    49965 49966 49967
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum548 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum548 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum548 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum549 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum549 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum549 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum549 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum549 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum550 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum550 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum550 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49967, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141991) =
      [(49965, 2), (49966, 2), (49967, 2)])

/-- Fully split scalar CSR row 141992, above 612847. -/
theorem row_141992 : ordinaryPi (FullData.A.row (141992 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 612847) := ⟨Elkies28.K28Z002.datum558.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141992 : Fin 149155) 612847
    Elkies28.K28Z002.datum558.translatedRoot Elkies28.K28Z002.datum559.translatedRoot Elkies28.K28Z002.datum560.translatedRoot
    Elkies28.K28Z002.datum558.exponent Elkies28.K28Z002.datum559.exponent Elkies28.K28Z002.datum560.exponent
    Elkies28.K28Z002.datum558.root Elkies28.K28Z002.datum559.root Elkies28.K28Z002.datum560.root
    49975 49976 49977
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum558 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum558 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum558 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum558 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum558 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49975, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum559 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum559 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum559 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum559 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum559 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum560 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum560 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum560 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum560 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum560 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49977, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141992) =
      [(49975, 2), (49976, 2), (49977, 2)])

/-- Fully split scalar CSR row 141993, above 612889. -/
theorem row_141993 : ordinaryPi (FullData.A.row (141993 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 612889) := ⟨Elkies28.K28Z002.datum562.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141993 : Fin 149155) 612889
    Elkies28.K28Z002.datum562.translatedRoot Elkies28.K28Z002.datum563.translatedRoot Elkies28.K28Z002.datum564.translatedRoot
    Elkies28.K28Z002.datum562.exponent Elkies28.K28Z002.datum563.exponent Elkies28.K28Z002.datum564.exponent
    Elkies28.K28Z002.datum562.root Elkies28.K28Z002.datum563.root Elkies28.K28Z002.datum564.root
    49979 49980 49981
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum562 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum562 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum562 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum563 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum563 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum563 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum564 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum564 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum564 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum564 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum564 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49981, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141993) =
      [(49979, 2), (49980, 2), (49981, 2)])

/-- Fully split scalar CSR row 141994, above 612947. -/
theorem row_141994 : ordinaryPi (FullData.A.row (141994 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 612947) := ⟨Elkies28.K28Z002.datum567.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141994 : Fin 149155) 612947
    Elkies28.K28Z002.datum567.translatedRoot Elkies28.K28Z002.datum568.translatedRoot Elkies28.K28Z002.datum569.translatedRoot
    Elkies28.K28Z002.datum567.exponent Elkies28.K28Z002.datum568.exponent Elkies28.K28Z002.datum569.exponent
    Elkies28.K28Z002.datum567.root Elkies28.K28Z002.datum568.root Elkies28.K28Z002.datum569.root
    49984 49985 49986
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum567 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum567 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum567 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum567 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum567 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum568 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum568 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum568 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum568 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum568 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum569 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum569 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum569 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum569 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum569 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49986, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141994) =
      [(49984, 2), (49985, 2), (49986, 2)])

/-- Fully split scalar CSR row 141995, above 613153. -/
theorem row_141995 : ordinaryPi (FullData.A.row (141995 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 613153) := ⟨Elkies28.K28Z002.datum577.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141995 : Fin 149155) 613153
    Elkies28.K28Z002.datum577.translatedRoot Elkies28.K28Z002.datum578.translatedRoot Elkies28.K28Z002.datum579.translatedRoot
    Elkies28.K28Z002.datum577.exponent Elkies28.K28Z002.datum578.exponent Elkies28.K28Z002.datum579.exponent
    Elkies28.K28Z002.datum577.root Elkies28.K28Z002.datum578.root Elkies28.K28Z002.datum579.root
    49994 49995 49996
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum577 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum577 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum577 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum577 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum577 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum578 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum578 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum578 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum578 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum578 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum579 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum579 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum579 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum579 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum579 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49996, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141995) =
      [(49994, 2), (49995, 2), (49996, 2)])

/-- Fully split scalar CSR row 141996, above 613163. -/
theorem row_141996 : ordinaryPi (FullData.A.row (141996 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 613163) := ⟨Elkies28.K28Z002.datum580.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141996 : Fin 149155) 613163
    Elkies28.K28Z002.datum580.translatedRoot Elkies28.K28Z002.datum581.translatedRoot Elkies28.K28Z002.datum582.translatedRoot
    Elkies28.K28Z002.datum580.exponent Elkies28.K28Z002.datum581.exponent Elkies28.K28Z002.datum582.exponent
    Elkies28.K28Z002.datum580.root Elkies28.K28Z002.datum581.root Elkies28.K28Z002.datum582.root
    49997 49998 49999
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum580 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum580 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum580 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum580 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum580 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49997, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum581 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum581 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum581 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum581 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum581 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum582 ∈ Elkies28.K28C249.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum582 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum582 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum582 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum582 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨49999, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141996) =
      [(49997, 2), (49998, 2), (49999, 2)])

/-- Fully split scalar CSR row 141997, above 613231. -/
theorem row_141997 : ordinaryPi (FullData.A.row (141997 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 613231) := ⟨Elkies28.K28Z002.datum591.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141997 : Fin 149155) 613231
    Elkies28.K28Z002.datum591.translatedRoot Elkies28.K28Z002.datum592.translatedRoot Elkies28.K28Z002.datum593.translatedRoot
    Elkies28.K28Z002.datum591.exponent Elkies28.K28Z002.datum592.exponent Elkies28.K28Z002.datum593.exponent
    Elkies28.K28Z002.datum591.root Elkies28.K28Z002.datum592.root Elkies28.K28Z002.datum593.root
    50008 50009 50010
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum591 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum591 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum591 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum591 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum591 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum592 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum592 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum592 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum592 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum592 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50009, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum593 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum593 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum593 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum593 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum593 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50010, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141997) =
      [(50008, 2), (50009, 2), (50010, 2)])

/-- Fully split scalar CSR row 141998, above 613289. -/
theorem row_141998 : ordinaryPi (FullData.A.row (141998 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 613289) := ⟨Elkies28.K28Z002.datum596.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141998 : Fin 149155) 613289
    Elkies28.K28Z002.datum596.translatedRoot Elkies28.K28Z002.datum597.translatedRoot Elkies28.K28Z002.datum598.translatedRoot
    Elkies28.K28Z002.datum596.exponent Elkies28.K28Z002.datum597.exponent Elkies28.K28Z002.datum598.exponent
    Elkies28.K28Z002.datum596.root Elkies28.K28Z002.datum597.root Elkies28.K28Z002.datum598.root
    50013 50014 50015
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum596 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum596 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum596 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum597 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum597 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum597 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum597 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum597 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum598 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum598 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum598 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum598 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum598 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50015, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141998) =
      [(50013, 2), (50014, 2), (50015, 2)])

/-- Fully split scalar CSR row 141999, above 613357. -/
theorem row_141999 : ordinaryPi (FullData.A.row (141999 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 613357) := ⟨Elkies28.K28Z002.datum601.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141999 : Fin 149155) 613357
    Elkies28.K28Z002.datum601.translatedRoot Elkies28.K28Z002.datum602.translatedRoot Elkies28.K28Z002.datum603.translatedRoot
    Elkies28.K28Z002.datum601.exponent Elkies28.K28Z002.datum602.exponent Elkies28.K28Z002.datum603.exponent
    Elkies28.K28Z002.datum601.root Elkies28.K28Z002.datum602.root Elkies28.K28Z002.datum603.root
    50018 50019 50020
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum601 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum601 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum601 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum602 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum602 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum602 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum602 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum602 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum603 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum603 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum603 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum603 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum603 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50020, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141999) =
      [(50018, 2), (50019, 2), (50020, 2)])

/-- Fully split scalar CSR row 142000, above 613363. -/
theorem row_142000 : ordinaryPi (FullData.A.row (142000 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 613363) := ⟨Elkies28.K28Z002.datum604.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142000 : Fin 149155) 613363
    Elkies28.K28Z002.datum604.translatedRoot Elkies28.K28Z002.datum605.translatedRoot Elkies28.K28Z002.datum606.translatedRoot
    Elkies28.K28Z002.datum604.exponent Elkies28.K28Z002.datum605.exponent Elkies28.K28Z002.datum606.exponent
    Elkies28.K28Z002.datum604.root Elkies28.K28Z002.datum605.root Elkies28.K28Z002.datum606.root
    50021 50022 50023
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum604 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum604 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum604 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum604 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum604 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum605 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum605 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum605 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum605 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum605 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum606 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum606 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum606 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum606 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum606 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50023, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142000) =
      [(50021, 2), (50022, 2), (50023, 2)])

/-- Fully split scalar CSR row 142001, above 613381. -/
theorem row_142001 : ordinaryPi (FullData.A.row (142001 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 613381) := ⟨Elkies28.K28Z002.datum608.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142001 : Fin 149155) 613381
    Elkies28.K28Z002.datum608.translatedRoot Elkies28.K28Z002.datum609.translatedRoot Elkies28.K28Z002.datum610.translatedRoot
    Elkies28.K28Z002.datum608.exponent Elkies28.K28Z002.datum609.exponent Elkies28.K28Z002.datum610.exponent
    Elkies28.K28Z002.datum608.root Elkies28.K28Z002.datum609.root Elkies28.K28Z002.datum610.root
    50025 50026 50027
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum608 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum608 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum608 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum608 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum608 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum609 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum609 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum609 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum609 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum609 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50026, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum610 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum610 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum610 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50027, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142001) =
      [(50025, 2), (50026, 2), (50027, 2)])

/-- Fully split scalar CSR row 142002, above 613549. -/
theorem row_142002 : ordinaryPi (FullData.A.row (142002 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 613549) := ⟨Elkies28.K28Z002.datum617.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142002 : Fin 149155) 613549
    Elkies28.K28Z002.datum617.translatedRoot Elkies28.K28Z002.datum618.translatedRoot Elkies28.K28Z002.datum619.translatedRoot
    Elkies28.K28Z002.datum617.exponent Elkies28.K28Z002.datum618.exponent Elkies28.K28Z002.datum619.exponent
    Elkies28.K28Z002.datum617.root Elkies28.K28Z002.datum618.root Elkies28.K28Z002.datum619.root
    50034 50035 50036
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum617 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum617 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum617 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum617 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum617 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum618 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum618 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum618 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum618 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum618 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50035, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum619 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum619 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum619 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum619 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum619 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50036, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142002) =
      [(50034, 2), (50035, 2), (50036, 2)])

/-- Fully split scalar CSR row 142003, above 613759. -/
theorem row_142003 : ordinaryPi (FullData.A.row (142003 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 613759) := ⟨Elkies28.K28Z002.datum623.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142003 : Fin 149155) 613759
    Elkies28.K28Z002.datum623.translatedRoot Elkies28.K28Z002.datum624.translatedRoot Elkies28.K28Z002.datum625.translatedRoot
    Elkies28.K28Z002.datum623.exponent Elkies28.K28Z002.datum624.exponent Elkies28.K28Z002.datum625.exponent
    Elkies28.K28Z002.datum623.root Elkies28.K28Z002.datum624.root Elkies28.K28Z002.datum625.root
    50040 50041 50042
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum623 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum623 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum623 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum623 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum623 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50040, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum624 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum624 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum624 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum624 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum624 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50041, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum625 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum625 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum625 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum625 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum625 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50042, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142003) =
      [(50040, 2), (50041, 2), (50042, 2)])

/-- Fully split scalar CSR row 142004, above 613763. -/
theorem row_142004 : ordinaryPi (FullData.A.row (142004 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 613763) := ⟨Elkies28.K28Z002.datum626.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142004 : Fin 149155) 613763
    Elkies28.K28Z002.datum626.translatedRoot Elkies28.K28Z002.datum627.translatedRoot Elkies28.K28Z002.datum628.translatedRoot
    Elkies28.K28Z002.datum626.exponent Elkies28.K28Z002.datum627.exponent Elkies28.K28Z002.datum628.exponent
    Elkies28.K28Z002.datum626.root Elkies28.K28Z002.datum627.root Elkies28.K28Z002.datum628.root
    50043 50044 50045
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum626 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum626 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum626 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum626 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum626 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum627 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum627 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum627 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum627 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum627 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum628 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum628 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum628 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum628 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum628 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50045, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142004) =
      [(50043, 2), (50044, 2), (50045, 2)])

/-- Fully split scalar CSR row 142005, above 613813. -/
theorem row_142005 : ordinaryPi (FullData.A.row (142005 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 613813) := ⟨Elkies28.K28Z002.datum630.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142005 : Fin 149155) 613813
    Elkies28.K28Z002.datum630.translatedRoot Elkies28.K28Z002.datum631.translatedRoot Elkies28.K28Z002.datum632.translatedRoot
    Elkies28.K28Z002.datum630.exponent Elkies28.K28Z002.datum631.exponent Elkies28.K28Z002.datum632.exponent
    Elkies28.K28Z002.datum630.root Elkies28.K28Z002.datum631.root Elkies28.K28Z002.datum632.root
    50047 50048 50049
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum630 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum630 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum630 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum630 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum630 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum631 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum631 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum631 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum632 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum632 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum632 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50049, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142005) =
      [(50047, 2), (50048, 2), (50049, 2)])

/-- Fully split scalar CSR row 142006, above 613849. -/
theorem row_142006 : ordinaryPi (FullData.A.row (142006 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 613849) := ⟨Elkies28.K28Z002.datum635.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142006 : Fin 149155) 613849
    Elkies28.K28Z002.datum635.translatedRoot Elkies28.K28Z002.datum636.translatedRoot Elkies28.K28Z002.datum637.translatedRoot
    Elkies28.K28Z002.datum635.exponent Elkies28.K28Z002.datum636.exponent Elkies28.K28Z002.datum637.exponent
    Elkies28.K28Z002.datum635.root Elkies28.K28Z002.datum636.root Elkies28.K28Z002.datum637.root
    50052 50053 50054
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum635 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum635 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum635 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum636 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum636 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum636 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum636 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum636 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum637 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum637 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum637 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum637 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum637 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50054, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142006) =
      [(50052, 2), (50053, 2), (50054, 2)])

/-- Fully split scalar CSR row 142007, above 614093. -/
theorem row_142007 : ordinaryPi (FullData.A.row (142007 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 614093) := ⟨Elkies28.K28Z002.datum646.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142007 : Fin 149155) 614093
    Elkies28.K28Z002.datum646.translatedRoot Elkies28.K28Z002.datum647.translatedRoot Elkies28.K28Z002.datum648.translatedRoot
    Elkies28.K28Z002.datum646.exponent Elkies28.K28Z002.datum647.exponent Elkies28.K28Z002.datum648.exponent
    Elkies28.K28Z002.datum646.root Elkies28.K28Z002.datum647.root Elkies28.K28Z002.datum648.root
    50063 50064 50065
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum646 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum646 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum646 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum646 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum646 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum647 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum647 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum647 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum647 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum647 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum648 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum648 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum648 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum648 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum648 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50065, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142007) =
      [(50063, 2), (50064, 2), (50065, 2)])

/-- Fully split scalar CSR row 142008, above 614129. -/
theorem row_142008 : ordinaryPi (FullData.A.row (142008 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 614129) := ⟨Elkies28.K28Z002.datum650.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142008 : Fin 149155) 614129
    Elkies28.K28Z002.datum650.translatedRoot Elkies28.K28Z002.datum651.translatedRoot Elkies28.K28Z002.datum652.translatedRoot
    Elkies28.K28Z002.datum650.exponent Elkies28.K28Z002.datum651.exponent Elkies28.K28Z002.datum652.exponent
    Elkies28.K28Z002.datum650.root Elkies28.K28Z002.datum651.root Elkies28.K28Z002.datum652.root
    50067 50068 50069
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum650 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum650 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum650 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum651 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum651 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum651 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum651 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum651 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum652 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum652 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum652 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50069, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142008) =
      [(50067, 2), (50068, 2), (50069, 2)])

/-- Fully split scalar CSR row 142009, above 614167. -/
theorem row_142009 : ordinaryPi (FullData.A.row (142009 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 614167) := ⟨Elkies28.K28Z002.datum655.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142009 : Fin 149155) 614167
    Elkies28.K28Z002.datum655.translatedRoot Elkies28.K28Z002.datum656.translatedRoot Elkies28.K28Z002.datum657.translatedRoot
    Elkies28.K28Z002.datum655.exponent Elkies28.K28Z002.datum656.exponent Elkies28.K28Z002.datum657.exponent
    Elkies28.K28Z002.datum655.root Elkies28.K28Z002.datum656.root Elkies28.K28Z002.datum657.root
    50072 50073 50074
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum655 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum655 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum655 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum656 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum656 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum656 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum656 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum656 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum657 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum657 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum657 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum657 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum657 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50074, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142009) =
      [(50072, 2), (50073, 2), (50074, 2)])

/-- Fully split scalar CSR row 142010, above 614177. -/
theorem row_142010 : ordinaryPi (FullData.A.row (142010 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 614177) := ⟨Elkies28.K28Z002.datum658.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142010 : Fin 149155) 614177
    Elkies28.K28Z002.datum658.translatedRoot Elkies28.K28Z002.datum659.translatedRoot Elkies28.K28Z002.datum660.translatedRoot
    Elkies28.K28Z002.datum658.exponent Elkies28.K28Z002.datum659.exponent Elkies28.K28Z002.datum660.exponent
    Elkies28.K28Z002.datum658.root Elkies28.K28Z002.datum659.root Elkies28.K28Z002.datum660.root
    50075 50076 50077
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum658 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum658 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum658 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum658 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum658 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum659 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum659 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum659 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum659 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum659 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum660 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum660 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum660 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum660 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum660 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50077, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142010) =
      [(50075, 2), (50076, 2), (50077, 2)])

/-- Fully split scalar CSR row 142011, above 614267. -/
theorem row_142011 : ordinaryPi (FullData.A.row (142011 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 614267) := ⟨Elkies28.K28Z002.datum664.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142011 : Fin 149155) 614267
    Elkies28.K28Z002.datum664.translatedRoot Elkies28.K28Z002.datum665.translatedRoot Elkies28.K28Z002.datum666.translatedRoot
    Elkies28.K28Z002.datum664.exponent Elkies28.K28Z002.datum665.exponent Elkies28.K28Z002.datum666.exponent
    Elkies28.K28Z002.datum664.root Elkies28.K28Z002.datum665.root Elkies28.K28Z002.datum666.root
    50081 50082 50083
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum664 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum664 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum664 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum664 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum664 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum665 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum665 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum665 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum665 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum665 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum666 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum666 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum666 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50083, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142011) =
      [(50081, 2), (50082, 2), (50083, 2)])

/-- Fully split scalar CSR row 142012, above 614333. -/
theorem row_142012 : ordinaryPi (FullData.A.row (142012 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 614333) := ⟨Elkies28.K28Z002.datum669.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142012 : Fin 149155) 614333
    Elkies28.K28Z002.datum669.translatedRoot Elkies28.K28Z002.datum670.translatedRoot Elkies28.K28Z002.datum671.translatedRoot
    Elkies28.K28Z002.datum669.exponent Elkies28.K28Z002.datum670.exponent Elkies28.K28Z002.datum671.exponent
    Elkies28.K28Z002.datum669.root Elkies28.K28Z002.datum670.root Elkies28.K28Z002.datum671.root
    50086 50087 50088
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum669 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum669 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum669 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum669 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum669 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum670 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum670 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum670 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum671 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum671 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum671 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum671 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum671 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50088, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142012) =
      [(50086, 2), (50087, 2), (50088, 2)])

/-- Fully split scalar CSR row 142013, above 614417. -/
theorem row_142013 : ordinaryPi (FullData.A.row (142013 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 614417) := ⟨Elkies28.K28Z002.datum673.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142013 : Fin 149155) 614417
    Elkies28.K28Z002.datum673.translatedRoot Elkies28.K28Z002.datum674.translatedRoot Elkies28.K28Z002.datum675.translatedRoot
    Elkies28.K28Z002.datum673.exponent Elkies28.K28Z002.datum674.exponent Elkies28.K28Z002.datum675.exponent
    Elkies28.K28Z002.datum673.root Elkies28.K28Z002.datum674.root Elkies28.K28Z002.datum675.root
    50090 50091 50092
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum673 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum673 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum673 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum673 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum673 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum674 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum674 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum674 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum675 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum675 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum675 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50092, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142013) =
      [(50090, 2), (50091, 2), (50092, 2)])

/-- Fully split scalar CSR row 142014, above 614623. -/
theorem row_142014 : ordinaryPi (FullData.A.row (142014 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 614623) := ⟨Elkies28.K28Z002.datum684.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142014 : Fin 149155) 614623
    Elkies28.K28Z002.datum684.translatedRoot Elkies28.K28Z002.datum685.translatedRoot Elkies28.K28Z002.datum686.translatedRoot
    Elkies28.K28Z002.datum684.exponent Elkies28.K28Z002.datum685.exponent Elkies28.K28Z002.datum686.exponent
    Elkies28.K28Z002.datum684.root Elkies28.K28Z002.datum685.root Elkies28.K28Z002.datum686.root
    50101 50102 50103
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum684 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum684 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum684 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum684 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum684 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum685 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum685 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum685 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum686 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum686 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum686 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50103, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142014) =
      [(50101, 2), (50102, 2), (50103, 2)])

/-- Fully split scalar CSR row 142015, above 614701. -/
theorem row_142015 : ordinaryPi (FullData.A.row (142015 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 614701) := ⟨Elkies28.K28Z002.datum692.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142015 : Fin 149155) 614701
    Elkies28.K28Z002.datum692.translatedRoot Elkies28.K28Z002.datum693.translatedRoot Elkies28.K28Z002.datum694.translatedRoot
    Elkies28.K28Z002.datum692.exponent Elkies28.K28Z002.datum693.exponent Elkies28.K28Z002.datum694.exponent
    Elkies28.K28Z002.datum692.root Elkies28.K28Z002.datum693.root Elkies28.K28Z002.datum694.root
    50109 50110 50111
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum692 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum692 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum692 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum693 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum693 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum693 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum694 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum694 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum694 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50111, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142015) =
      [(50109, 2), (50110, 2), (50111, 2)])

/-- Fully split scalar CSR row 142016, above 614827. -/
theorem row_142016 : ordinaryPi (FullData.A.row (142016 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 614827) := ⟨Elkies28.K28Z002.datum699.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142016 : Fin 149155) 614827
    Elkies28.K28Z002.datum699.translatedRoot Elkies28.K28Z002.datum700.translatedRoot Elkies28.K28Z002.datum701.translatedRoot
    Elkies28.K28Z002.datum699.exponent Elkies28.K28Z002.datum700.exponent Elkies28.K28Z002.datum701.exponent
    Elkies28.K28Z002.datum699.root Elkies28.K28Z002.datum700.root Elkies28.K28Z002.datum701.root
    50116 50117 50118
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum699 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum699 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum699 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum700 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum700 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum700 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum701 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum701 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum701 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50118, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142016) =
      [(50116, 2), (50117, 2), (50118, 2)])

/-- Fully split scalar CSR row 142017, above 614851. -/
theorem row_142017 : ordinaryPi (FullData.A.row (142017 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 614851) := ⟨Elkies28.K28Z002.datum704.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142017 : Fin 149155) 614851
    Elkies28.K28Z002.datum704.translatedRoot Elkies28.K28Z002.datum705.translatedRoot Elkies28.K28Z002.datum706.translatedRoot
    Elkies28.K28Z002.datum704.exponent Elkies28.K28Z002.datum705.exponent Elkies28.K28Z002.datum706.exponent
    Elkies28.K28Z002.datum704.root Elkies28.K28Z002.datum705.root Elkies28.K28Z002.datum706.root
    50121 50122 50123
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum704 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum704 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum704 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum704 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum704 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum705 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum705 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum705 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum705 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum705 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum706 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum706 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum706 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum706 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum706 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50123, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142017) =
      [(50121, 2), (50122, 2), (50123, 2)])

/-- Fully split scalar CSR row 142018, above 615067. -/
theorem row_142018 : ordinaryPi (FullData.A.row (142018 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 615067) := ⟨Elkies28.K28Z002.datum713.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142018 : Fin 149155) 615067
    Elkies28.K28Z002.datum713.translatedRoot Elkies28.K28Z002.datum714.translatedRoot Elkies28.K28Z002.datum715.translatedRoot
    Elkies28.K28Z002.datum713.exponent Elkies28.K28Z002.datum714.exponent Elkies28.K28Z002.datum715.exponent
    Elkies28.K28Z002.datum713.root Elkies28.K28Z002.datum714.root Elkies28.K28Z002.datum715.root
    50130 50131 50132
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum713 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum713 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum713 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum713 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum713 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum714 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum714 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum714 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum714 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum714 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum715 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum715 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum715 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum715 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum715 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50132, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142018) =
      [(50130, 2), (50131, 2), (50132, 2)])

/-- Fully split scalar CSR row 142019, above 615299. -/
theorem row_142019 : ordinaryPi (FullData.A.row (142019 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 615299) := ⟨Elkies28.K28Z002.datum723.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142019 : Fin 149155) 615299
    Elkies28.K28Z002.datum723.translatedRoot Elkies28.K28Z002.datum724.translatedRoot Elkies28.K28Z002.datum725.translatedRoot
    Elkies28.K28Z002.datum723.exponent Elkies28.K28Z002.datum724.exponent Elkies28.K28Z002.datum725.exponent
    Elkies28.K28Z002.datum723.root Elkies28.K28Z002.datum724.root Elkies28.K28Z002.datum725.root
    50140 50141 50142
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum723 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum723 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum723 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum723 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum723 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50140, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum724 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum724 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum724 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum724 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum724 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum725 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum725 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum725 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum725 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum725 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50142, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142019) =
      [(50140, 2), (50141, 2), (50142, 2)])

/-- Fully split scalar CSR row 142020, above 615337. -/
theorem row_142020 : ordinaryPi (FullData.A.row (142020 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 615337) := ⟨Elkies28.K28Z002.datum726.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142020 : Fin 149155) 615337
    Elkies28.K28Z002.datum726.translatedRoot Elkies28.K28Z002.datum727.translatedRoot Elkies28.K28Z002.datum728.translatedRoot
    Elkies28.K28Z002.datum726.exponent Elkies28.K28Z002.datum727.exponent Elkies28.K28Z002.datum728.exponent
    Elkies28.K28Z002.datum726.root Elkies28.K28Z002.datum727.root Elkies28.K28Z002.datum728.root
    50143 50144 50145
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum726 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum726 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum726 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum726 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum726 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum727 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum727 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum727 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum727 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum727 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum728 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum728 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum728 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum728 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum728 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50145, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142020) =
      [(50143, 2), (50144, 2), (50145, 2)])

/-- Fully split scalar CSR row 142021, above 615473. -/
theorem row_142021 : ordinaryPi (FullData.A.row (142021 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 615473) := ⟨Elkies28.K28Z002.datum735.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142021 : Fin 149155) 615473
    Elkies28.K28Z002.datum735.translatedRoot Elkies28.K28Z002.datum736.translatedRoot Elkies28.K28Z002.datum737.translatedRoot
    Elkies28.K28Z002.datum735.exponent Elkies28.K28Z002.datum736.exponent Elkies28.K28Z002.datum737.exponent
    Elkies28.K28Z002.datum735.root Elkies28.K28Z002.datum736.root Elkies28.K28Z002.datum737.root
    50152 50153 50154
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum735 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum735 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum735 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum735 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum735 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum736 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum736 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum736 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum736 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum736 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum737 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum737 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum737 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum737 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum737 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50154, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142021) =
      [(50152, 2), (50153, 2), (50154, 2)])

/-- Fully split scalar CSR row 142022, above 615709. -/
theorem row_142022 : ordinaryPi (FullData.A.row (142022 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 615709) := ⟨Elkies28.K28Z002.datum750.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142022 : Fin 149155) 615709
    Elkies28.K28Z002.datum750.translatedRoot Elkies28.K28Z002.datum751.translatedRoot Elkies28.K28Z002.datum752.translatedRoot
    Elkies28.K28Z002.datum750.exponent Elkies28.K28Z002.datum751.exponent Elkies28.K28Z002.datum752.exponent
    Elkies28.K28Z002.datum750.root Elkies28.K28Z002.datum751.root Elkies28.K28Z002.datum752.root
    50167 50168 50169
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum750 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum750 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum750 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum750 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum750 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50167, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum751 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum751 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum751 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum751 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum751 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum752 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum752 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum752 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum752 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum752 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50169, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142022) =
      [(50167, 2), (50168, 2), (50169, 2)])

/-- Fully split scalar CSR row 142023, above 615731. -/
theorem row_142023 : ordinaryPi (FullData.A.row (142023 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 615731) := ⟨Elkies28.K28Z002.datum754.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142023 : Fin 149155) 615731
    Elkies28.K28Z002.datum754.translatedRoot Elkies28.K28Z002.datum755.translatedRoot Elkies28.K28Z002.datum756.translatedRoot
    Elkies28.K28Z002.datum754.exponent Elkies28.K28Z002.datum755.exponent Elkies28.K28Z002.datum756.exponent
    Elkies28.K28Z002.datum754.root Elkies28.K28Z002.datum755.root Elkies28.K28Z002.datum756.root
    50171 50172 50173
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum754 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum754 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum754 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum754 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum754 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum755 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum755 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum755 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum755 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum755 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum756 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum756 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum756 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum756 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum756 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50173, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142023) =
      [(50171, 2), (50172, 2), (50173, 2)])

/-- Fully split scalar CSR row 142024, above 615749. -/
theorem row_142024 : ordinaryPi (FullData.A.row (142024 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 615749) := ⟨Elkies28.K28Z002.datum757.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142024 : Fin 149155) 615749
    Elkies28.K28Z002.datum757.translatedRoot Elkies28.K28Z002.datum758.translatedRoot Elkies28.K28Z002.datum759.translatedRoot
    Elkies28.K28Z002.datum757.exponent Elkies28.K28Z002.datum758.exponent Elkies28.K28Z002.datum759.exponent
    Elkies28.K28Z002.datum757.root Elkies28.K28Z002.datum758.root Elkies28.K28Z002.datum759.root
    50174 50175 50176
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum757 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum757 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum757 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum757 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum757 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum758 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum758 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum758 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum758 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum758 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum759 ∈ Elkies28.K28C250.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum759 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum759 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum759 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum759 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50176, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142024) =
      [(50174, 2), (50175, 2), (50176, 2)])

/-- Fully split scalar CSR row 142025, above 616391. -/
theorem row_142025 : ordinaryPi (FullData.A.row (142025 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 616391) := ⟨Elkies28.K28Z002.datum796.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142025 : Fin 149155) 616391
    Elkies28.K28Z002.datum796.translatedRoot Elkies28.K28Z002.datum797.translatedRoot Elkies28.K28Z002.datum798.translatedRoot
    Elkies28.K28Z002.datum796.exponent Elkies28.K28Z002.datum797.exponent Elkies28.K28Z002.datum798.exponent
    Elkies28.K28Z002.datum796.root Elkies28.K28Z002.datum797.root Elkies28.K28Z002.datum798.root
    50213 50214 50215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum796 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum796 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum796 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum797 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum797 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum797 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum798 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum798 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum798 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142025) =
      [(50213, 2), (50214, 2), (50215, 2)])

/-- Fully split scalar CSR row 142026, above 616433. -/
theorem row_142026 : ordinaryPi (FullData.A.row (142026 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 616433) := ⟨Elkies28.K28Z002.datum800.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142026 : Fin 149155) 616433
    Elkies28.K28Z002.datum800.translatedRoot Elkies28.K28Z002.datum801.translatedRoot Elkies28.K28Z002.datum802.translatedRoot
    Elkies28.K28Z002.datum800.exponent Elkies28.K28Z002.datum801.exponent Elkies28.K28Z002.datum802.exponent
    Elkies28.K28Z002.datum800.root Elkies28.K28Z002.datum801.root Elkies28.K28Z002.datum802.root
    50217 50218 50219
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum800 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum800 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum800 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum800 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum800 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum801 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum801 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum801 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum801 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum801 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum802 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum802 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum802 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum802 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum802 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50219, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142026) =
      [(50217, 2), (50218, 2), (50219, 2)])

/-- Fully split scalar CSR row 142027, above 616459. -/
theorem row_142027 : ordinaryPi (FullData.A.row (142027 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 616459) := ⟨Elkies28.K28Z002.datum803.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142027 : Fin 149155) 616459
    Elkies28.K28Z002.datum803.translatedRoot Elkies28.K28Z002.datum804.translatedRoot Elkies28.K28Z002.datum805.translatedRoot
    Elkies28.K28Z002.datum803.exponent Elkies28.K28Z002.datum804.exponent Elkies28.K28Z002.datum805.exponent
    Elkies28.K28Z002.datum803.root Elkies28.K28Z002.datum804.root Elkies28.K28Z002.datum805.root
    50220 50221 50222
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum803 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum803 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum803 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum803 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum803 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum804 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum804 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum804 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum805 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum805 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum805 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50222, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142027) =
      [(50220, 2), (50221, 2), (50222, 2)])

/-- Fully split scalar CSR row 142028, above 616481. -/
theorem row_142028 : ordinaryPi (FullData.A.row (142028 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 616481) := ⟨Elkies28.K28Z002.datum806.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142028 : Fin 149155) 616481
    Elkies28.K28Z002.datum806.translatedRoot Elkies28.K28Z002.datum807.translatedRoot Elkies28.K28Z002.datum808.translatedRoot
    Elkies28.K28Z002.datum806.exponent Elkies28.K28Z002.datum807.exponent Elkies28.K28Z002.datum808.exponent
    Elkies28.K28Z002.datum806.root Elkies28.K28Z002.datum807.root Elkies28.K28Z002.datum808.root
    50223 50224 50225
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum806 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum806 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum806 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum806 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum806 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum807 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum807 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum807 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum807 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum807 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum808 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum808 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum808 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum808 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum808 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50225, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142028) =
      [(50223, 2), (50224, 2), (50225, 2)])

/-- Fully split scalar CSR row 142029, above 616489. -/
theorem row_142029 : ordinaryPi (FullData.A.row (142029 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 616489) := ⟨Elkies28.K28Z002.datum809.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142029 : Fin 149155) 616489
    Elkies28.K28Z002.datum809.translatedRoot Elkies28.K28Z002.datum810.translatedRoot Elkies28.K28Z002.datum811.translatedRoot
    Elkies28.K28Z002.datum809.exponent Elkies28.K28Z002.datum810.exponent Elkies28.K28Z002.datum811.exponent
    Elkies28.K28Z002.datum809.root Elkies28.K28Z002.datum810.root Elkies28.K28Z002.datum811.root
    50226 50227 50228
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum809 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum809 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum809 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum809 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum809 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum810 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum810 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum810 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum810 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum810 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum811 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum811 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum811 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum811 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum811 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50228, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142029) =
      [(50226, 2), (50227, 2), (50228, 2)])

/-- Fully split scalar CSR row 142030, above 616523. -/
theorem row_142030 : ordinaryPi (FullData.A.row (142030 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 616523) := ⟨Elkies28.K28Z002.datum815.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142030 : Fin 149155) 616523
    Elkies28.K28Z002.datum815.translatedRoot Elkies28.K28Z002.datum816.translatedRoot Elkies28.K28Z002.datum817.translatedRoot
    Elkies28.K28Z002.datum815.exponent Elkies28.K28Z002.datum816.exponent Elkies28.K28Z002.datum817.exponent
    Elkies28.K28Z002.datum815.root Elkies28.K28Z002.datum816.root Elkies28.K28Z002.datum817.root
    50232 50233 50234
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum815 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum815 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum815 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum815 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum815 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum816 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum816 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum816 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum816 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum816 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum817 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum817 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum817 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum817 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum817 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50234, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142030) =
      [(50232, 2), (50233, 2), (50234, 2)])

/-- Fully split scalar CSR row 142031, above 616537. -/
theorem row_142031 : ordinaryPi (FullData.A.row (142031 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 616537) := ⟨Elkies28.K28Z002.datum819.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142031 : Fin 149155) 616537
    Elkies28.K28Z002.datum819.translatedRoot Elkies28.K28Z002.datum820.translatedRoot Elkies28.K28Z002.datum821.translatedRoot
    Elkies28.K28Z002.datum819.exponent Elkies28.K28Z002.datum820.exponent Elkies28.K28Z002.datum821.exponent
    Elkies28.K28Z002.datum819.root Elkies28.K28Z002.datum820.root Elkies28.K28Z002.datum821.root
    50236 50237 50238
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum819 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum819 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum819 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum819 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum819 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50236, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum820 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum820 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum820 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum820 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum820 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum821 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum821 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum821 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum821 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum821 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50238, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142031) =
      [(50236, 2), (50237, 2), (50238, 2)])

/-- Fully split scalar CSR row 142032, above 616547. -/
theorem row_142032 : ordinaryPi (FullData.A.row (142032 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 616547) := ⟨Elkies28.K28Z002.datum822.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142032 : Fin 149155) 616547
    Elkies28.K28Z002.datum822.translatedRoot Elkies28.K28Z002.datum823.translatedRoot Elkies28.K28Z002.datum824.translatedRoot
    Elkies28.K28Z002.datum822.exponent Elkies28.K28Z002.datum823.exponent Elkies28.K28Z002.datum824.exponent
    Elkies28.K28Z002.datum822.root Elkies28.K28Z002.datum823.root Elkies28.K28Z002.datum824.root
    50239 50240 50241
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum822 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum822 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum822 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum822 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum822 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50239, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum823 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum823 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum823 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum823 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum823 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum824 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum824 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum824 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum824 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum824 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50241, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142032) =
      [(50239, 2), (50240, 2), (50241, 2)])

/-- Fully split scalar CSR row 142033, above 616589. -/
theorem row_142033 : ordinaryPi (FullData.A.row (142033 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 616589) := ⟨Elkies28.K28Z002.datum825.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142033 : Fin 149155) 616589
    Elkies28.K28Z002.datum825.translatedRoot Elkies28.K28Z002.datum826.translatedRoot Elkies28.K28Z002.datum827.translatedRoot
    Elkies28.K28Z002.datum825.exponent Elkies28.K28Z002.datum826.exponent Elkies28.K28Z002.datum827.exponent
    Elkies28.K28Z002.datum825.root Elkies28.K28Z002.datum826.root Elkies28.K28Z002.datum827.root
    50242 50243 50244
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum825 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum825 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum825 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum825 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum825 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50242, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum826 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum826 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum826 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum826 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum826 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum827 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum827 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum827 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum827 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum827 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50244, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142033) =
      [(50242, 2), (50243, 2), (50244, 2)])

/-- Fully split scalar CSR row 142034, above 616597. -/
theorem row_142034 : ordinaryPi (FullData.A.row (142034 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 616597) := ⟨Elkies28.K28Z002.datum828.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142034 : Fin 149155) 616597
    Elkies28.K28Z002.datum828.translatedRoot Elkies28.K28Z002.datum829.translatedRoot Elkies28.K28Z002.datum830.translatedRoot
    Elkies28.K28Z002.datum828.exponent Elkies28.K28Z002.datum829.exponent Elkies28.K28Z002.datum830.exponent
    Elkies28.K28Z002.datum828.root Elkies28.K28Z002.datum829.root Elkies28.K28Z002.datum830.root
    50245 50246 50247
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum828 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum828 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum828 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum829 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum829 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum829 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum829 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum829 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50246, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum830 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum830 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum830 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum830 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum830 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50247, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142034) =
      [(50245, 2), (50246, 2), (50247, 2)])

/-- Fully split scalar CSR row 142035, above 616703. -/
theorem row_142035 : ordinaryPi (FullData.A.row (142035 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 616703) := ⟨Elkies28.K28Z002.datum835.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142035 : Fin 149155) 616703
    Elkies28.K28Z002.datum835.translatedRoot Elkies28.K28Z002.datum836.translatedRoot Elkies28.K28Z002.datum837.translatedRoot
    Elkies28.K28Z002.datum835.exponent Elkies28.K28Z002.datum836.exponent Elkies28.K28Z002.datum837.exponent
    Elkies28.K28Z002.datum835.root Elkies28.K28Z002.datum836.root Elkies28.K28Z002.datum837.root
    50252 50253 50254
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum835 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum835 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum835 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum835 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum835 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum836 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum836 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum836 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum837 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum837 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum837 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum837 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum837 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50254, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142035) =
      [(50252, 2), (50253, 2), (50254, 2)])

/-- Fully split scalar CSR row 142036, above 616741. -/
theorem row_142036 : ordinaryPi (FullData.A.row (142036 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 616741) := ⟨Elkies28.K28Z002.datum839.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142036 : Fin 149155) 616741
    Elkies28.K28Z002.datum839.translatedRoot Elkies28.K28Z002.datum840.translatedRoot Elkies28.K28Z002.datum841.translatedRoot
    Elkies28.K28Z002.datum839.exponent Elkies28.K28Z002.datum840.exponent Elkies28.K28Z002.datum841.exponent
    Elkies28.K28Z002.datum839.root Elkies28.K28Z002.datum840.root Elkies28.K28Z002.datum841.root
    50256 50257 50258
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum839 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum839 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum839 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum839 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum839 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum840 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum840 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum840 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum840 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum840 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50257, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum841 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum841 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum841 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum841 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum841 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50258, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142036) =
      [(50256, 2), (50257, 2), (50258, 2)])

/-- Fully split scalar CSR row 142037, above 616757. -/
theorem row_142037 : ordinaryPi (FullData.A.row (142037 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 616757) := ⟨Elkies28.K28Z002.datum842.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142037 : Fin 149155) 616757
    Elkies28.K28Z002.datum842.translatedRoot Elkies28.K28Z002.datum843.translatedRoot Elkies28.K28Z002.datum844.translatedRoot
    Elkies28.K28Z002.datum842.exponent Elkies28.K28Z002.datum843.exponent Elkies28.K28Z002.datum844.exponent
    Elkies28.K28Z002.datum842.root Elkies28.K28Z002.datum843.root Elkies28.K28Z002.datum844.root
    50259 50260 50261
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum842 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum842 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum842 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum842 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum842 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum843 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum843 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum843 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum843 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum843 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum844 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum844 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum844 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum844 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum844 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50261, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142037) =
      [(50259, 2), (50260, 2), (50261, 2)])

/-- Fully split scalar CSR row 142038, above 616793. -/
theorem row_142038 : ordinaryPi (FullData.A.row (142038 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 616793) := ⟨Elkies28.K28Z002.datum848.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142038 : Fin 149155) 616793
    Elkies28.K28Z002.datum848.translatedRoot Elkies28.K28Z002.datum849.translatedRoot Elkies28.K28Z002.datum850.translatedRoot
    Elkies28.K28Z002.datum848.exponent Elkies28.K28Z002.datum849.exponent Elkies28.K28Z002.datum850.exponent
    Elkies28.K28Z002.datum848.root Elkies28.K28Z002.datum849.root Elkies28.K28Z002.datum850.root
    50265 50266 50267
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum848 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum848 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum848 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum849 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum849 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum849 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum850 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum850 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum850 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum850 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum850 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50267, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142038) =
      [(50265, 2), (50266, 2), (50267, 2)])

/-- Fully split scalar CSR row 142039, above 616841. -/
theorem row_142039 : ordinaryPi (FullData.A.row (142039 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 616841) := ⟨Elkies28.K28Z002.datum852.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142039 : Fin 149155) 616841
    Elkies28.K28Z002.datum852.translatedRoot Elkies28.K28Z002.datum853.translatedRoot Elkies28.K28Z002.datum854.translatedRoot
    Elkies28.K28Z002.datum852.exponent Elkies28.K28Z002.datum853.exponent Elkies28.K28Z002.datum854.exponent
    Elkies28.K28Z002.datum852.root Elkies28.K28Z002.datum853.root Elkies28.K28Z002.datum854.root
    50269 50270 50271
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum852 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum852 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum852 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum852 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum852 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50269, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum853 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum853 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum853 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum853 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum853 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50270, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum854 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum854 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum854 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum854 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum854 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50271, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142039) =
      [(50269, 2), (50270, 2), (50271, 2)])

/-- Fully split scalar CSR row 142040, above 616871. -/
theorem row_142040 : ordinaryPi (FullData.A.row (142040 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 616871) := ⟨Elkies28.K28Z002.datum857.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142040 : Fin 149155) 616871
    Elkies28.K28Z002.datum857.translatedRoot Elkies28.K28Z002.datum858.translatedRoot Elkies28.K28Z002.datum859.translatedRoot
    Elkies28.K28Z002.datum857.exponent Elkies28.K28Z002.datum858.exponent Elkies28.K28Z002.datum859.exponent
    Elkies28.K28Z002.datum857.root Elkies28.K28Z002.datum858.root Elkies28.K28Z002.datum859.root
    50274 50275 50276
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum857 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum857 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum857 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum858 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum858 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum858 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum859 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum859 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum859 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum859 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum859 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50276, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142040) =
      [(50274, 2), (50275, 2), (50276, 2)])

/-- Fully split scalar CSR row 142041, above 617077. -/
theorem row_142041 : ordinaryPi (FullData.A.row (142041 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 617077) := ⟨Elkies28.K28Z002.datum868.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142041 : Fin 149155) 617077
    Elkies28.K28Z002.datum868.translatedRoot Elkies28.K28Z002.datum869.translatedRoot Elkies28.K28Z002.datum870.translatedRoot
    Elkies28.K28Z002.datum868.exponent Elkies28.K28Z002.datum869.exponent Elkies28.K28Z002.datum870.exponent
    Elkies28.K28Z002.datum868.root Elkies28.K28Z002.datum869.root Elkies28.K28Z002.datum870.root
    50285 50286 50287
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum868 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum868 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum868 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum868 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum868 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50285, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum869 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum869 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum869 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum869 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum869 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum870 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum870 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum870 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum870 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum870 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50287, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142041) =
      [(50285, 2), (50286, 2), (50287, 2)])

/-- Fully split scalar CSR row 142042, above 617153. -/
theorem row_142042 : ordinaryPi (FullData.A.row (142042 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 617153) := ⟨Elkies28.K28Z002.datum874.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142042 : Fin 149155) 617153
    Elkies28.K28Z002.datum874.translatedRoot Elkies28.K28Z002.datum875.translatedRoot Elkies28.K28Z002.datum876.translatedRoot
    Elkies28.K28Z002.datum874.exponent Elkies28.K28Z002.datum875.exponent Elkies28.K28Z002.datum876.exponent
    Elkies28.K28Z002.datum874.root Elkies28.K28Z002.datum875.root Elkies28.K28Z002.datum876.root
    50291 50292 50293
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum874 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum874 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum874 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum874 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum874 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50291, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum875 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum875 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum875 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum875 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum875 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum876 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum876 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum876 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum876 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum876 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50293, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142042) =
      [(50291, 2), (50292, 2), (50293, 2)])

/-- Fully split scalar CSR row 142043, above 617231. -/
theorem row_142043 : ordinaryPi (FullData.A.row (142043 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 617231) := ⟨Elkies28.K28Z002.datum879.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142043 : Fin 149155) 617231
    Elkies28.K28Z002.datum879.translatedRoot Elkies28.K28Z002.datum880.translatedRoot Elkies28.K28Z002.datum881.translatedRoot
    Elkies28.K28Z002.datum879.exponent Elkies28.K28Z002.datum880.exponent Elkies28.K28Z002.datum881.exponent
    Elkies28.K28Z002.datum879.root Elkies28.K28Z002.datum880.root Elkies28.K28Z002.datum881.root
    50296 50297 50298
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum879 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum879 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum879 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum879 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum879 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum880 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum880 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum880 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum881 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum881 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum881 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum881 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum881 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50298, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142043) =
      [(50296, 2), (50297, 2), (50298, 2)])

/-- Fully split scalar CSR row 142044, above 617237. -/
theorem row_142044 : ordinaryPi (FullData.A.row (142044 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 617237) := ⟨Elkies28.K28Z002.datum882.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142044 : Fin 149155) 617237
    Elkies28.K28Z002.datum882.translatedRoot Elkies28.K28Z002.datum883.translatedRoot Elkies28.K28Z002.datum884.translatedRoot
    Elkies28.K28Z002.datum882.exponent Elkies28.K28Z002.datum883.exponent Elkies28.K28Z002.datum884.exponent
    Elkies28.K28Z002.datum882.root Elkies28.K28Z002.datum883.root Elkies28.K28Z002.datum884.root
    50299 50300 50301
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum882 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum882 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum882 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum882 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum882 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50299, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum883 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum883 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum883 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum883 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum883 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum884 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum884 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum884 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum884 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum884 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50301, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142044) =
      [(50299, 2), (50300, 2), (50301, 2)])

/-- Fully split scalar CSR row 142045, above 617257. -/
theorem row_142045 : ordinaryPi (FullData.A.row (142045 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 617257) := ⟨Elkies28.K28Z002.datum885.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142045 : Fin 149155) 617257
    Elkies28.K28Z002.datum885.translatedRoot Elkies28.K28Z002.datum886.translatedRoot Elkies28.K28Z002.datum887.translatedRoot
    Elkies28.K28Z002.datum885.exponent Elkies28.K28Z002.datum886.exponent Elkies28.K28Z002.datum887.exponent
    Elkies28.K28Z002.datum885.root Elkies28.K28Z002.datum886.root Elkies28.K28Z002.datum887.root
    50302 50303 50304
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum885 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum885 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum885 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum886 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum886 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum886 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum886 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum886 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum887 ∈ Elkies28.K28C251.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum887 ∈ Elkies28.K28T00N031.rawData := by
        rw [Elkies28.K28T00N031.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum887 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨50304, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142045) =
      [(50302, 2), (50303, 2), (50304, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
