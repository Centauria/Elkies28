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
/-- Fully split scalar CSR row 143146, above 709777. -/
theorem row_143146 : ordinaryPi (FullData.A.row (143146 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 709777) := ⟨Elkies28.K28Z009.datum668.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143146 : Fin 149155) 709777
    Elkies28.K28Z009.datum668.translatedRoot Elkies28.K28Z009.datum669.translatedRoot Elkies28.K28Z009.datum670.translatedRoot
    Elkies28.K28Z009.datum668.exponent Elkies28.K28Z009.datum669.exponent Elkies28.K28Z009.datum670.exponent
    Elkies28.K28Z009.datum668.root Elkies28.K28Z009.datum669.root Elkies28.K28Z009.datum670.root
    57085 57086 57087
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum668 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum668 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum668 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum669 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum669 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum669 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum669 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum669 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum670 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum670 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum670 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57087, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143146) =
      [(57085, 2), (57086, 2), (57087, 2)])

/-- Fully split scalar CSR row 143147, above 709831. -/
theorem row_143147 : ordinaryPi (FullData.A.row (143147 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 709831) := ⟨Elkies28.K28Z009.datum673.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143147 : Fin 149155) 709831
    Elkies28.K28Z009.datum673.translatedRoot Elkies28.K28Z009.datum674.translatedRoot Elkies28.K28Z009.datum675.translatedRoot
    Elkies28.K28Z009.datum673.exponent Elkies28.K28Z009.datum674.exponent Elkies28.K28Z009.datum675.exponent
    Elkies28.K28Z009.datum673.root Elkies28.K28Z009.datum674.root Elkies28.K28Z009.datum675.root
    57090 57091 57092
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum673 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum673 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum673 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum673 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum673 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum674 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum674 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum674 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum675 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum675 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum675 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57092, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143147) =
      [(57090, 2), (57091, 2), (57092, 2)])

/-- Fully split scalar CSR row 143148, above 709927. -/
theorem row_143148 : ordinaryPi (FullData.A.row (143148 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 709927) := ⟨Elkies28.K28Z009.datum680.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143148 : Fin 149155) 709927
    Elkies28.K28Z009.datum680.translatedRoot Elkies28.K28Z009.datum681.translatedRoot Elkies28.K28Z009.datum682.translatedRoot
    Elkies28.K28Z009.datum680.exponent Elkies28.K28Z009.datum681.exponent Elkies28.K28Z009.datum682.exponent
    Elkies28.K28Z009.datum680.root Elkies28.K28Z009.datum681.root Elkies28.K28Z009.datum682.root
    57097 57098 57099
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum680 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum680 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum680 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum681 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum681 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum681 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum681 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum681 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum682 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum682 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum682 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57099, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143148) =
      [(57097, 2), (57098, 2), (57099, 2)])

/-- Fully split scalar CSR row 143149, above 710009. -/
theorem row_143149 : ordinaryPi (FullData.A.row (143149 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 710009) := ⟨Elkies28.K28Z009.datum685.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143149 : Fin 149155) 710009
    Elkies28.K28Z009.datum685.translatedRoot Elkies28.K28Z009.datum686.translatedRoot Elkies28.K28Z009.datum687.translatedRoot
    Elkies28.K28Z009.datum685.exponent Elkies28.K28Z009.datum686.exponent Elkies28.K28Z009.datum687.exponent
    Elkies28.K28Z009.datum685.root Elkies28.K28Z009.datum686.root Elkies28.K28Z009.datum687.root
    57102 57103 57104
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum685 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum685 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum685 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum686 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum686 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum686 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum687 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum687 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum687 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57104, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143149) =
      [(57102, 2), (57103, 2), (57104, 2)])

/-- Fully split scalar CSR row 143150, above 710081. -/
theorem row_143150 : ordinaryPi (FullData.A.row (143150 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 710081) := ⟨Elkies28.K28Z009.datum692.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143150 : Fin 149155) 710081
    Elkies28.K28Z009.datum692.translatedRoot Elkies28.K28Z009.datum693.translatedRoot Elkies28.K28Z009.datum694.translatedRoot
    Elkies28.K28Z009.datum692.exponent Elkies28.K28Z009.datum693.exponent Elkies28.K28Z009.datum694.exponent
    Elkies28.K28Z009.datum692.root Elkies28.K28Z009.datum693.root Elkies28.K28Z009.datum694.root
    57109 57110 57111
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum692 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum692 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum692 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum693 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum693 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum693 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum694 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum694 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum694 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57111, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143150) =
      [(57109, 2), (57110, 2), (57111, 2)])

/-- Fully split scalar CSR row 143151, above 710219. -/
theorem row_143151 : ordinaryPi (FullData.A.row (143151 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 710219) := ⟨Elkies28.K28Z009.datum696.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143151 : Fin 149155) 710219
    Elkies28.K28Z009.datum696.translatedRoot Elkies28.K28Z009.datum697.translatedRoot Elkies28.K28Z009.datum698.translatedRoot
    Elkies28.K28Z009.datum696.exponent Elkies28.K28Z009.datum697.exponent Elkies28.K28Z009.datum698.exponent
    Elkies28.K28Z009.datum696.root Elkies28.K28Z009.datum697.root Elkies28.K28Z009.datum698.root
    57113 57114 57115
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum696 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum696 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum696 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum696 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum696 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum697 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum697 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum697 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum698 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum698 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum698 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum698 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum698 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57115, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143151) =
      [(57113, 2), (57114, 2), (57115, 2)])

/-- Fully split scalar CSR row 143152, above 710257. -/
theorem row_143152 : ordinaryPi (FullData.A.row (143152 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 710257) := ⟨Elkies28.K28Z009.datum700.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143152 : Fin 149155) 710257
    Elkies28.K28Z009.datum700.translatedRoot Elkies28.K28Z009.datum701.translatedRoot Elkies28.K28Z009.datum702.translatedRoot
    Elkies28.K28Z009.datum700.exponent Elkies28.K28Z009.datum701.exponent Elkies28.K28Z009.datum702.exponent
    Elkies28.K28Z009.datum700.root Elkies28.K28Z009.datum701.root Elkies28.K28Z009.datum702.root
    57117 57118 57119
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum700 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum700 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum700 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum701 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum701 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum701 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum702 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum702 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum702 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum702 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum702 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57119, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143152) =
      [(57117, 2), (57118, 2), (57119, 2)])

/-- Fully split scalar CSR row 143153, above 710299. -/
theorem row_143153 : ordinaryPi (FullData.A.row (143153 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 710299) := ⟨Elkies28.K28Z009.datum705.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143153 : Fin 149155) 710299
    Elkies28.K28Z009.datum705.translatedRoot Elkies28.K28Z009.datum706.translatedRoot Elkies28.K28Z009.datum707.translatedRoot
    Elkies28.K28Z009.datum705.exponent Elkies28.K28Z009.datum706.exponent Elkies28.K28Z009.datum707.exponent
    Elkies28.K28Z009.datum705.root Elkies28.K28Z009.datum706.root Elkies28.K28Z009.datum707.root
    57122 57123 57124
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum705 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum705 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum705 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum705 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum705 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum706 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum706 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum706 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum706 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum706 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum707 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum707 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum707 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum707 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum707 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57124, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143153) =
      [(57122, 2), (57123, 2), (57124, 2)])

/-- Fully split scalar CSR row 143154, above 710371. -/
theorem row_143154 : ordinaryPi (FullData.A.row (143154 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 710371) := ⟨Elkies28.K28Z009.datum710.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143154 : Fin 149155) 710371
    Elkies28.K28Z009.datum710.translatedRoot Elkies28.K28Z009.datum711.translatedRoot Elkies28.K28Z009.datum712.translatedRoot
    Elkies28.K28Z009.datum710.exponent Elkies28.K28Z009.datum711.exponent Elkies28.K28Z009.datum712.exponent
    Elkies28.K28Z009.datum710.root Elkies28.K28Z009.datum711.root Elkies28.K28Z009.datum712.root
    57127 57128 57129
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum710 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum710 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum710 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum711 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum711 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum711 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum712 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum712 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum712 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57129, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143154) =
      [(57127, 2), (57128, 2), (57129, 2)])

/-- Fully split scalar CSR row 143155, above 710443. -/
theorem row_143155 : ordinaryPi (FullData.A.row (143155 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 710443) := ⟨Elkies28.K28Z009.datum716.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143155 : Fin 149155) 710443
    Elkies28.K28Z009.datum716.translatedRoot Elkies28.K28Z009.datum717.translatedRoot Elkies28.K28Z009.datum718.translatedRoot
    Elkies28.K28Z009.datum716.exponent Elkies28.K28Z009.datum717.exponent Elkies28.K28Z009.datum718.exponent
    Elkies28.K28Z009.datum716.root Elkies28.K28Z009.datum717.root Elkies28.K28Z009.datum718.root
    57133 57134 57135
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum716 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum716 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum716 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum716 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum716 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum717 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum717 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum717 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum717 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum717 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum718 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum718 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum718 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum718 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum718 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57135, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143155) =
      [(57133, 2), (57134, 2), (57135, 2)])

/-- Fully split scalar CSR row 143156, above 710483. -/
theorem row_143156 : ordinaryPi (FullData.A.row (143156 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 710483) := ⟨Elkies28.K28Z009.datum722.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143156 : Fin 149155) 710483
    Elkies28.K28Z009.datum722.translatedRoot Elkies28.K28Z009.datum723.translatedRoot Elkies28.K28Z009.datum724.translatedRoot
    Elkies28.K28Z009.datum722.exponent Elkies28.K28Z009.datum723.exponent Elkies28.K28Z009.datum724.exponent
    Elkies28.K28Z009.datum722.root Elkies28.K28Z009.datum723.root Elkies28.K28Z009.datum724.root
    57139 57140 57141
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum722 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum722 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum722 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum722 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum722 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum723 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum723 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum723 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum723 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum723 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57140, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum724 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum724 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum724 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum724 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum724 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57141, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143156) =
      [(57139, 2), (57140, 2), (57141, 2)])

/-- Fully split scalar CSR row 143157, above 710513. -/
theorem row_143157 : ordinaryPi (FullData.A.row (143157 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 710513) := ⟨Elkies28.K28Z009.datum725.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143157 : Fin 149155) 710513
    Elkies28.K28Z009.datum725.translatedRoot Elkies28.K28Z009.datum726.translatedRoot Elkies28.K28Z009.datum727.translatedRoot
    Elkies28.K28Z009.datum725.exponent Elkies28.K28Z009.datum726.exponent Elkies28.K28Z009.datum727.exponent
    Elkies28.K28Z009.datum725.root Elkies28.K28Z009.datum726.root Elkies28.K28Z009.datum727.root
    57142 57143 57144
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum725 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum725 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum725 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum725 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum725 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum726 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum726 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum726 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum726 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum726 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum727 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum727 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum727 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum727 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum727 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57144, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143157) =
      [(57142, 2), (57143, 2), (57144, 2)])

/-- Fully split scalar CSR row 143158, above 710693. -/
theorem row_143158 : ordinaryPi (FullData.A.row (143158 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 710693) := ⟨Elkies28.K28Z009.datum737.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143158 : Fin 149155) 710693
    Elkies28.K28Z009.datum737.translatedRoot Elkies28.K28Z009.datum738.translatedRoot Elkies28.K28Z009.datum739.translatedRoot
    Elkies28.K28Z009.datum737.exponent Elkies28.K28Z009.datum738.exponent Elkies28.K28Z009.datum739.exponent
    Elkies28.K28Z009.datum737.root Elkies28.K28Z009.datum738.root Elkies28.K28Z009.datum739.root
    57154 57155 57156
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum737 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum737 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum737 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum737 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum737 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum738 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum738 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum738 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum738 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum738 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57155, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum739 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum739 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum739 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum739 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum739 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57156, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143158) =
      [(57154, 2), (57155, 2), (57156, 2)])

/-- Fully split scalar CSR row 143159, above 711001. -/
theorem row_143159 : ordinaryPi (FullData.A.row (143159 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 711001) := ⟨Elkies28.K28Z009.datum753.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143159 : Fin 149155) 711001
    Elkies28.K28Z009.datum753.translatedRoot Elkies28.K28Z009.datum754.translatedRoot Elkies28.K28Z009.datum755.translatedRoot
    Elkies28.K28Z009.datum753.exponent Elkies28.K28Z009.datum754.exponent Elkies28.K28Z009.datum755.exponent
    Elkies28.K28Z009.datum753.root Elkies28.K28Z009.datum754.root Elkies28.K28Z009.datum755.root
    57170 57171 57172
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum753 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum753 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum753 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum753 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum753 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum754 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum754 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum754 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum754 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum754 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum755 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum755 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum755 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum755 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum755 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57172, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143159) =
      [(57170, 2), (57171, 2), (57172, 2)])

/-- Fully split scalar CSR row 143160, above 711287. -/
theorem row_143160 : ordinaryPi (FullData.A.row (143160 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 711287) := ⟨Elkies28.K28Z009.datum767.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143160 : Fin 149155) 711287
    Elkies28.K28Z009.datum767.translatedRoot Elkies28.K28Z009.datum768.translatedRoot Elkies28.K28Z009.datum769.translatedRoot
    Elkies28.K28Z009.datum767.exponent Elkies28.K28Z009.datum768.exponent Elkies28.K28Z009.datum769.exponent
    Elkies28.K28Z009.datum767.root Elkies28.K28Z009.datum768.root Elkies28.K28Z009.datum769.root
    57184 57185 57186
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum767 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum767 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum767 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum767 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum767 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum768 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum768 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum768 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum768 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum768 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum769 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum769 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum769 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum769 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum769 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57186, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143160) =
      [(57184, 2), (57185, 2), (57186, 2)])

/-- Fully split scalar CSR row 143161, above 711437. -/
theorem row_143161 : ordinaryPi (FullData.A.row (143161 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 711437) := ⟨Elkies28.K28Z009.datum777.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143161 : Fin 149155) 711437
    Elkies28.K28Z009.datum777.translatedRoot Elkies28.K28Z009.datum778.translatedRoot Elkies28.K28Z009.datum779.translatedRoot
    Elkies28.K28Z009.datum777.exponent Elkies28.K28Z009.datum778.exponent Elkies28.K28Z009.datum779.exponent
    Elkies28.K28Z009.datum777.root Elkies28.K28Z009.datum778.root Elkies28.K28Z009.datum779.root
    57194 57195 57196
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum777 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum777 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum777 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum777 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum777 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum778 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum778 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum778 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum779 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum779 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum779 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57196, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143161) =
      [(57194, 2), (57195, 2), (57196, 2)])

/-- Fully split scalar CSR row 143162, above 711497. -/
theorem row_143162 : ordinaryPi (FullData.A.row (143162 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 711497) := ⟨Elkies28.K28Z009.datum781.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143162 : Fin 149155) 711497
    Elkies28.K28Z009.datum781.translatedRoot Elkies28.K28Z009.datum782.translatedRoot Elkies28.K28Z009.datum783.translatedRoot
    Elkies28.K28Z009.datum781.exponent Elkies28.K28Z009.datum782.exponent Elkies28.K28Z009.datum783.exponent
    Elkies28.K28Z009.datum781.root Elkies28.K28Z009.datum782.root Elkies28.K28Z009.datum783.root
    57198 57199 57200
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum781 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum781 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum781 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum782 ∈ Elkies28.K28C285.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum782 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum782 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum782 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum782 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum783 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum783 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum783 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum783 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum783 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57200, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143162) =
      [(57198, 2), (57199, 2), (57200, 2)])

/-- Fully split scalar CSR row 143163, above 711523. -/
theorem row_143163 : ordinaryPi (FullData.A.row (143163 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 711523) := ⟨Elkies28.K28Z009.datum785.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143163 : Fin 149155) 711523
    Elkies28.K28Z009.datum785.translatedRoot Elkies28.K28Z009.datum786.translatedRoot Elkies28.K28Z009.datum787.translatedRoot
    Elkies28.K28Z009.datum785.exponent Elkies28.K28Z009.datum786.exponent Elkies28.K28Z009.datum787.exponent
    Elkies28.K28Z009.datum785.root Elkies28.K28Z009.datum786.root Elkies28.K28Z009.datum787.root
    57202 57203 57204
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum785 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum785 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum785 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum785 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum785 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum786 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum786 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum786 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum786 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum786 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum787 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum787 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum787 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum787 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum787 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57204, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143163) =
      [(57202, 2), (57203, 2), (57204, 2)])

/-- Fully split scalar CSR row 143164, above 711539. -/
theorem row_143164 : ordinaryPi (FullData.A.row (143164 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 711539) := ⟨Elkies28.K28Z009.datum788.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143164 : Fin 149155) 711539
    Elkies28.K28Z009.datum788.translatedRoot Elkies28.K28Z009.datum789.translatedRoot Elkies28.K28Z009.datum790.translatedRoot
    Elkies28.K28Z009.datum788.exponent Elkies28.K28Z009.datum789.exponent Elkies28.K28Z009.datum790.exponent
    Elkies28.K28Z009.datum788.root Elkies28.K28Z009.datum789.root Elkies28.K28Z009.datum790.root
    57205 57206 57207
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum788 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum788 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum788 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum788 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum788 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum789 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum789 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum789 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum790 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum790 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum790 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum790 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum790 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57207, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143164) =
      [(57205, 2), (57206, 2), (57207, 2)])

/-- Fully split scalar CSR row 143165, above 711583. -/
theorem row_143165 : ordinaryPi (FullData.A.row (143165 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 711583) := ⟨Elkies28.K28Z009.datum791.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143165 : Fin 149155) 711583
    Elkies28.K28Z009.datum791.translatedRoot Elkies28.K28Z009.datum792.translatedRoot Elkies28.K28Z009.datum793.translatedRoot
    Elkies28.K28Z009.datum791.exponent Elkies28.K28Z009.datum792.exponent Elkies28.K28Z009.datum793.exponent
    Elkies28.K28Z009.datum791.root Elkies28.K28Z009.datum792.root Elkies28.K28Z009.datum793.root
    57208 57209 57210
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum791 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum791 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum791 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum791 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum791 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum792 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum792 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum792 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum793 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum793 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum793 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57210, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143165) =
      [(57208, 2), (57209, 2), (57210, 2)])

/-- Fully split scalar CSR row 143166, above 711649. -/
theorem row_143166 : ordinaryPi (FullData.A.row (143166 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 711649) := ⟨Elkies28.K28Z009.datum797.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143166 : Fin 149155) 711649
    Elkies28.K28Z009.datum797.translatedRoot Elkies28.K28Z009.datum798.translatedRoot Elkies28.K28Z009.datum799.translatedRoot
    Elkies28.K28Z009.datum797.exponent Elkies28.K28Z009.datum798.exponent Elkies28.K28Z009.datum799.exponent
    Elkies28.K28Z009.datum797.root Elkies28.K28Z009.datum798.root Elkies28.K28Z009.datum799.root
    57214 57215 57216
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum797 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum797 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum797 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum798 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum798 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum798 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57215, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum799 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum799 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum799 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum799 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum799 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57216, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143166) =
      [(57214, 2), (57215, 2), (57216, 2)])

/-- Fully split scalar CSR row 143167, above 711707. -/
theorem row_143167 : ordinaryPi (FullData.A.row (143167 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 711707) := ⟨Elkies28.K28Z009.datum803.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143167 : Fin 149155) 711707
    Elkies28.K28Z009.datum803.translatedRoot Elkies28.K28Z009.datum804.translatedRoot Elkies28.K28Z009.datum805.translatedRoot
    Elkies28.K28Z009.datum803.exponent Elkies28.K28Z009.datum804.exponent Elkies28.K28Z009.datum805.exponent
    Elkies28.K28Z009.datum803.root Elkies28.K28Z009.datum804.root Elkies28.K28Z009.datum805.root
    57220 57221 57222
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum803 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum803 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum803 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum803 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum803 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum804 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum804 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum804 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum805 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum805 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum805 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57222, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143167) =
      [(57220, 2), (57221, 2), (57222, 2)])

/-- Fully split scalar CSR row 143168, above 711709. -/
theorem row_143168 : ordinaryPi (FullData.A.row (143168 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 711709) := ⟨Elkies28.K28Z009.datum806.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143168 : Fin 149155) 711709
    Elkies28.K28Z009.datum806.translatedRoot Elkies28.K28Z009.datum807.translatedRoot Elkies28.K28Z009.datum808.translatedRoot
    Elkies28.K28Z009.datum806.exponent Elkies28.K28Z009.datum807.exponent Elkies28.K28Z009.datum808.exponent
    Elkies28.K28Z009.datum806.root Elkies28.K28Z009.datum807.root Elkies28.K28Z009.datum808.root
    57223 57224 57225
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum806 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum806 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum806 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum806 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum806 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum807 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum807 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum807 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum807 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum807 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum808 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum808 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum808 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum808 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum808 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57225, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143168) =
      [(57223, 2), (57224, 2), (57225, 2)])

/-- Fully split scalar CSR row 143169, above 711731. -/
theorem row_143169 : ordinaryPi (FullData.A.row (143169 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 711731) := ⟨Elkies28.K28Z009.datum810.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143169 : Fin 149155) 711731
    Elkies28.K28Z009.datum810.translatedRoot Elkies28.K28Z009.datum811.translatedRoot Elkies28.K28Z009.datum812.translatedRoot
    Elkies28.K28Z009.datum810.exponent Elkies28.K28Z009.datum811.exponent Elkies28.K28Z009.datum812.exponent
    Elkies28.K28Z009.datum810.root Elkies28.K28Z009.datum811.root Elkies28.K28Z009.datum812.root
    57227 57228 57229
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum810 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum810 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum810 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum810 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum810 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum811 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum811 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum811 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum811 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum811 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57228, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum812 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum812 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum812 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum812 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum812 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57229, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143169) =
      [(57227, 2), (57228, 2), (57229, 2)])

/-- Fully split scalar CSR row 143170, above 711877. -/
theorem row_143170 : ordinaryPi (FullData.A.row (143170 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 711877) := ⟨Elkies28.K28Z009.datum821.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143170 : Fin 149155) 711877
    Elkies28.K28Z009.datum821.translatedRoot Elkies28.K28Z009.datum822.translatedRoot Elkies28.K28Z009.datum823.translatedRoot
    Elkies28.K28Z009.datum821.exponent Elkies28.K28Z009.datum822.exponent Elkies28.K28Z009.datum823.exponent
    Elkies28.K28Z009.datum821.root Elkies28.K28Z009.datum822.root Elkies28.K28Z009.datum823.root
    57238 57239 57240
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum821 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum821 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum821 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum821 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum821 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum822 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum822 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum822 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum822 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum822 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57239, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum823 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum823 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum823 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum823 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum823 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57240, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143170) =
      [(57238, 2), (57239, 2), (57240, 2)])

/-- Fully split scalar CSR row 143171, above 711929. -/
theorem row_143171 : ordinaryPi (FullData.A.row (143171 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 711929) := ⟨Elkies28.K28Z009.datum825.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143171 : Fin 149155) 711929
    Elkies28.K28Z009.datum825.translatedRoot Elkies28.K28Z009.datum826.translatedRoot Elkies28.K28Z009.datum827.translatedRoot
    Elkies28.K28Z009.datum825.exponent Elkies28.K28Z009.datum826.exponent Elkies28.K28Z009.datum827.exponent
    Elkies28.K28Z009.datum825.root Elkies28.K28Z009.datum826.root Elkies28.K28Z009.datum827.root
    57242 57243 57244
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum825 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum825 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum825 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum825 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum825 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57242, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum826 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum826 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum826 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum826 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum826 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum827 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum827 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum827 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum827 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum827 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57244, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143171) =
      [(57242, 2), (57243, 2), (57244, 2)])

/-- Fully split scalar CSR row 143172, above 711967. -/
theorem row_143172 : ordinaryPi (FullData.A.row (143172 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 711967) := ⟨Elkies28.K28Z009.datum828.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143172 : Fin 149155) 711967
    Elkies28.K28Z009.datum828.translatedRoot Elkies28.K28Z009.datum829.translatedRoot Elkies28.K28Z009.datum830.translatedRoot
    Elkies28.K28Z009.datum828.exponent Elkies28.K28Z009.datum829.exponent Elkies28.K28Z009.datum830.exponent
    Elkies28.K28Z009.datum828.root Elkies28.K28Z009.datum829.root Elkies28.K28Z009.datum830.root
    57245 57246 57247
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum828 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum828 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum828 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum829 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum829 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum829 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum829 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum829 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57246, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum830 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum830 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum830 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum830 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum830 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57247, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143172) =
      [(57245, 2), (57246, 2), (57247, 2)])

/-- Fully split scalar CSR row 143173, above 712067. -/
theorem row_143173 : ordinaryPi (FullData.A.row (143173 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 712067) := ⟨Elkies28.K28Z009.datum834.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143173 : Fin 149155) 712067
    Elkies28.K28Z009.datum834.translatedRoot Elkies28.K28Z009.datum835.translatedRoot Elkies28.K28Z009.datum836.translatedRoot
    Elkies28.K28Z009.datum834.exponent Elkies28.K28Z009.datum835.exponent Elkies28.K28Z009.datum836.exponent
    Elkies28.K28Z009.datum834.root Elkies28.K28Z009.datum835.root Elkies28.K28Z009.datum836.root
    57251 57252 57253
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum834 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum834 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum834 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum834 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum834 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum835 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum835 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum835 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum835 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum835 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum836 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum836 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum836 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57253, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143173) =
      [(57251, 2), (57252, 2), (57253, 2)])

/-- Fully split scalar CSR row 143174, above 712093. -/
theorem row_143174 : ordinaryPi (FullData.A.row (143174 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 712093) := ⟨Elkies28.K28Z009.datum837.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143174 : Fin 149155) 712093
    Elkies28.K28Z009.datum837.translatedRoot Elkies28.K28Z009.datum838.translatedRoot Elkies28.K28Z009.datum839.translatedRoot
    Elkies28.K28Z009.datum837.exponent Elkies28.K28Z009.datum838.exponent Elkies28.K28Z009.datum839.exponent
    Elkies28.K28Z009.datum837.root Elkies28.K28Z009.datum838.root Elkies28.K28Z009.datum839.root
    57254 57255 57256
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum837 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum837 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum837 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum837 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum837 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum838 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum838 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum838 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum839 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum839 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum839 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum839 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum839 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57256, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143174) =
      [(57254, 2), (57255, 2), (57256, 2)])

/-- Fully split scalar CSR row 143175, above 712109. -/
theorem row_143175 : ordinaryPi (FullData.A.row (143175 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 712109) := ⟨Elkies28.K28Z009.datum840.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143175 : Fin 149155) 712109
    Elkies28.K28Z009.datum840.translatedRoot Elkies28.K28Z009.datum841.translatedRoot Elkies28.K28Z009.datum842.translatedRoot
    Elkies28.K28Z009.datum840.exponent Elkies28.K28Z009.datum841.exponent Elkies28.K28Z009.datum842.exponent
    Elkies28.K28Z009.datum840.root Elkies28.K28Z009.datum841.root Elkies28.K28Z009.datum842.root
    57257 57258 57259
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum840 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum840 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum840 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum840 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum840 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57257, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum841 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum841 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum841 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum841 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum841 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum842 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum842 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum842 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum842 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum842 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57259, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143175) =
      [(57257, 2), (57258, 2), (57259, 2)])

/-- Fully split scalar CSR row 143176, above 712219. -/
theorem row_143176 : ordinaryPi (FullData.A.row (143176 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 712219) := ⟨Elkies28.K28Z009.datum848.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143176 : Fin 149155) 712219
    Elkies28.K28Z009.datum848.translatedRoot Elkies28.K28Z009.datum849.translatedRoot Elkies28.K28Z009.datum850.translatedRoot
    Elkies28.K28Z009.datum848.exponent Elkies28.K28Z009.datum849.exponent Elkies28.K28Z009.datum850.exponent
    Elkies28.K28Z009.datum848.root Elkies28.K28Z009.datum849.root Elkies28.K28Z009.datum850.root
    57265 57266 57267
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum848 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum848 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum848 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum849 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum849 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum849 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum850 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum850 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum850 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum850 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum850 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57267, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143176) =
      [(57265, 2), (57266, 2), (57267, 2)])

/-- Fully split scalar CSR row 143177, above 712331. -/
theorem row_143177 : ordinaryPi (FullData.A.row (143177 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 712331) := ⟨Elkies28.K28Z009.datum856.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143177 : Fin 149155) 712331
    Elkies28.K28Z009.datum856.translatedRoot Elkies28.K28Z009.datum857.translatedRoot Elkies28.K28Z009.datum858.translatedRoot
    Elkies28.K28Z009.datum856.exponent Elkies28.K28Z009.datum857.exponent Elkies28.K28Z009.datum858.exponent
    Elkies28.K28Z009.datum856.root Elkies28.K28Z009.datum857.root Elkies28.K28Z009.datum858.root
    57273 57274 57275
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum856 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum856 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum856 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum857 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum857 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum857 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum858 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum858 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum858 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57275, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143177) =
      [(57273, 2), (57274, 2), (57275, 2)])

/-- Fully split scalar CSR row 143178, above 712489. -/
theorem row_143178 : ordinaryPi (FullData.A.row (143178 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 712489) := ⟨Elkies28.K28Z009.datum866.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143178 : Fin 149155) 712489
    Elkies28.K28Z009.datum866.translatedRoot Elkies28.K28Z009.datum867.translatedRoot Elkies28.K28Z009.datum868.translatedRoot
    Elkies28.K28Z009.datum866.exponent Elkies28.K28Z009.datum867.exponent Elkies28.K28Z009.datum868.exponent
    Elkies28.K28Z009.datum866.root Elkies28.K28Z009.datum867.root Elkies28.K28Z009.datum868.root
    57283 57284 57285
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum866 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum866 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum866 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum866 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum866 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum867 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum867 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum867 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum867 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum867 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum868 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum868 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum868 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum868 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum868 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57285, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143178) =
      [(57283, 2), (57284, 2), (57285, 2)])

/-- Fully split scalar CSR row 143179, above 712511. -/
theorem row_143179 : ordinaryPi (FullData.A.row (143179 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 712511) := ⟨Elkies28.K28Z009.datum871.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143179 : Fin 149155) 712511
    Elkies28.K28Z009.datum871.translatedRoot Elkies28.K28Z009.datum872.translatedRoot Elkies28.K28Z009.datum873.translatedRoot
    Elkies28.K28Z009.datum871.exponent Elkies28.K28Z009.datum872.exponent Elkies28.K28Z009.datum873.exponent
    Elkies28.K28Z009.datum871.root Elkies28.K28Z009.datum872.root Elkies28.K28Z009.datum873.root
    57288 57289 57290
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum871 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum871 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum871 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum872 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum872 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum872 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum873 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum873 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum873 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum873 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum873 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57290, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143179) =
      [(57288, 2), (57289, 2), (57290, 2)])

/-- Fully split scalar CSR row 143180, above 712561. -/
theorem row_143180 : ordinaryPi (FullData.A.row (143180 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 712561) := ⟨Elkies28.K28Z009.datum874.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143180 : Fin 149155) 712561
    Elkies28.K28Z009.datum874.translatedRoot Elkies28.K28Z009.datum875.translatedRoot Elkies28.K28Z009.datum876.translatedRoot
    Elkies28.K28Z009.datum874.exponent Elkies28.K28Z009.datum875.exponent Elkies28.K28Z009.datum876.exponent
    Elkies28.K28Z009.datum874.root Elkies28.K28Z009.datum875.root Elkies28.K28Z009.datum876.root
    57291 57292 57293
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum874 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum874 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum874 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum874 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum874 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57291, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum875 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum875 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum875 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum875 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum875 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum876 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum876 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum876 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum876 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum876 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57293, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143180) =
      [(57291, 2), (57292, 2), (57293, 2)])

/-- Fully split scalar CSR row 143181, above 712711. -/
theorem row_143181 : ordinaryPi (FullData.A.row (143181 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 712711) := ⟨Elkies28.K28Z009.datum885.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143181 : Fin 149155) 712711
    Elkies28.K28Z009.datum885.translatedRoot Elkies28.K28Z009.datum886.translatedRoot Elkies28.K28Z009.datum887.translatedRoot
    Elkies28.K28Z009.datum885.exponent Elkies28.K28Z009.datum886.exponent Elkies28.K28Z009.datum887.exponent
    Elkies28.K28Z009.datum885.root Elkies28.K28Z009.datum886.root Elkies28.K28Z009.datum887.root
    57302 57303 57304
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum885 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum885 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum885 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum886 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum886 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum886 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum886 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum886 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum887 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum887 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum887 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57304, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143181) =
      [(57302, 2), (57303, 2), (57304, 2)])

/-- Fully split scalar CSR row 143182, above 712781. -/
theorem row_143182 : ordinaryPi (FullData.A.row (143182 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 712781) := ⟨Elkies28.K28Z009.datum888.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143182 : Fin 149155) 712781
    Elkies28.K28Z009.datum888.translatedRoot Elkies28.K28Z009.datum889.translatedRoot Elkies28.K28Z009.datum890.translatedRoot
    Elkies28.K28Z009.datum888.exponent Elkies28.K28Z009.datum889.exponent Elkies28.K28Z009.datum890.exponent
    Elkies28.K28Z009.datum888.root Elkies28.K28Z009.datum889.root Elkies28.K28Z009.datum890.root
    57305 57306 57307
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum888 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum888 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum888 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum888 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum888 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum889 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum889 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum889 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum889 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum889 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum890 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum890 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum890 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum890 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum890 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57307, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143182) =
      [(57305, 2), (57306, 2), (57307, 2)])

/-- Fully split scalar CSR row 143183, above 712883. -/
theorem row_143183 : ordinaryPi (FullData.A.row (143183 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 712883) := ⟨Elkies28.K28Z009.datum895.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143183 : Fin 149155) 712883
    Elkies28.K28Z009.datum895.translatedRoot Elkies28.K28Z009.datum896.translatedRoot Elkies28.K28Z009.datum897.translatedRoot
    Elkies28.K28Z009.datum895.exponent Elkies28.K28Z009.datum896.exponent Elkies28.K28Z009.datum897.exponent
    Elkies28.K28Z009.datum895.root Elkies28.K28Z009.datum896.root Elkies28.K28Z009.datum897.root
    57312 57313 57314
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum895 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum895 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum895 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum895 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum895 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum896 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum896 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum896 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum896 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum896 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum897 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum897 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum897 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57314, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143183) =
      [(57312, 2), (57313, 2), (57314, 2)])

/-- Fully split scalar CSR row 143184, above 712927. -/
theorem row_143184 : ordinaryPi (FullData.A.row (143184 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 712927) := ⟨Elkies28.K28Z009.datum901.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143184 : Fin 149155) 712927
    Elkies28.K28Z009.datum901.translatedRoot Elkies28.K28Z009.datum902.translatedRoot Elkies28.K28Z009.datum903.translatedRoot
    Elkies28.K28Z009.datum901.exponent Elkies28.K28Z009.datum902.exponent Elkies28.K28Z009.datum903.exponent
    Elkies28.K28Z009.datum901.root Elkies28.K28Z009.datum902.root Elkies28.K28Z009.datum903.root
    57318 57319 57320
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum901 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum901 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum901 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum901 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum901 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum902 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum902 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum902 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum902 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum902 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum903 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum903 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum903 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum903 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum903 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57320, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143184) =
      [(57318, 2), (57319, 2), (57320, 2)])

/-- Fully split scalar CSR row 143185, above 713117. -/
theorem row_143185 : ordinaryPi (FullData.A.row (143185 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 713117) := ⟨Elkies28.K28Z009.datum912.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143185 : Fin 149155) 713117
    Elkies28.K28Z009.datum912.translatedRoot Elkies28.K28Z009.datum913.translatedRoot Elkies28.K28Z009.datum914.translatedRoot
    Elkies28.K28Z009.datum912.exponent Elkies28.K28Z009.datum913.exponent Elkies28.K28Z009.datum914.exponent
    Elkies28.K28Z009.datum912.root Elkies28.K28Z009.datum913.root Elkies28.K28Z009.datum914.root
    57329 57330 57331
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum912 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum912 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum912 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum912 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum912 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum913 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum913 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum913 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum913 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum913 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum914 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum914 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum914 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum914 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum914 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57331, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143185) =
      [(57329, 2), (57330, 2), (57331, 2)])

/-- Fully split scalar CSR row 143186, above 713129. -/
theorem row_143186 : ordinaryPi (FullData.A.row (143186 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 713129) := ⟨Elkies28.K28Z009.datum915.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143186 : Fin 149155) 713129
    Elkies28.K28Z009.datum915.translatedRoot Elkies28.K28Z009.datum916.translatedRoot Elkies28.K28Z009.datum917.translatedRoot
    Elkies28.K28Z009.datum915.exponent Elkies28.K28Z009.datum916.exponent Elkies28.K28Z009.datum917.exponent
    Elkies28.K28Z009.datum915.root Elkies28.K28Z009.datum916.root Elkies28.K28Z009.datum917.root
    57332 57333 57334
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum915 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum915 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum915 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum916 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum916 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum916 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum916 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum916 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum917 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum917 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum917 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57334, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143186) =
      [(57332, 2), (57333, 2), (57334, 2)])

/-- Fully split scalar CSR row 143187, above 713147. -/
theorem row_143187 : ordinaryPi (FullData.A.row (143187 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 713147) := ⟨Elkies28.K28Z009.datum918.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143187 : Fin 149155) 713147
    Elkies28.K28Z009.datum918.translatedRoot Elkies28.K28Z009.datum919.translatedRoot Elkies28.K28Z009.datum920.translatedRoot
    Elkies28.K28Z009.datum918.exponent Elkies28.K28Z009.datum919.exponent Elkies28.K28Z009.datum920.exponent
    Elkies28.K28Z009.datum918.root Elkies28.K28Z009.datum919.root Elkies28.K28Z009.datum920.root
    57335 57336 57337
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum918 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum918 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum918 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum919 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum919 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum919 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum919 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum919 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum920 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum920 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum920 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57337, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143187) =
      [(57335, 2), (57336, 2), (57337, 2)])

/-- Fully split scalar CSR row 143188, above 713159. -/
theorem row_143188 : ordinaryPi (FullData.A.row (143188 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 713159) := ⟨Elkies28.K28Z009.datum921.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143188 : Fin 149155) 713159
    Elkies28.K28Z009.datum921.translatedRoot Elkies28.K28Z009.datum922.translatedRoot Elkies28.K28Z009.datum923.translatedRoot
    Elkies28.K28Z009.datum921.exponent Elkies28.K28Z009.datum922.exponent Elkies28.K28Z009.datum923.exponent
    Elkies28.K28Z009.datum921.root Elkies28.K28Z009.datum922.root Elkies28.K28Z009.datum923.root
    57338 57339 57340
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum921 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum921 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum921 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum921 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum921 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum922 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum922 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum922 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum923 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum923 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum923 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57340, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143188) =
      [(57338, 2), (57339, 2), (57340, 2)])

/-- Fully split scalar CSR row 143189, above 713239. -/
theorem row_143189 : ordinaryPi (FullData.A.row (143189 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 713239) := ⟨Elkies28.K28Z009.datum930.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143189 : Fin 149155) 713239
    Elkies28.K28Z009.datum930.translatedRoot Elkies28.K28Z009.datum931.translatedRoot Elkies28.K28Z009.datum932.translatedRoot
    Elkies28.K28Z009.datum930.exponent Elkies28.K28Z009.datum931.exponent Elkies28.K28Z009.datum932.exponent
    Elkies28.K28Z009.datum930.root Elkies28.K28Z009.datum931.root Elkies28.K28Z009.datum932.root
    57347 57348 57349
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum930 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum930 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum930 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum931 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum931 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum931 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum932 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum932 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum932 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum932 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum932 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57349, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143189) =
      [(57347, 2), (57348, 2), (57349, 2)])

/-- Fully split scalar CSR row 143190, above 713243. -/
theorem row_143190 : ordinaryPi (FullData.A.row (143190 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 713243) := ⟨Elkies28.K28Z009.datum933.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143190 : Fin 149155) 713243
    Elkies28.K28Z009.datum933.translatedRoot Elkies28.K28Z009.datum934.translatedRoot Elkies28.K28Z009.datum935.translatedRoot
    Elkies28.K28Z009.datum933.exponent Elkies28.K28Z009.datum934.exponent Elkies28.K28Z009.datum935.exponent
    Elkies28.K28Z009.datum933.root Elkies28.K28Z009.datum934.root Elkies28.K28Z009.datum935.root
    57350 57351 57352
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum933 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum933 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum933 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum933 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum933 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum934 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum934 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum934 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum934 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum934 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum935 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum935 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum935 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum935 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum935 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57352, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143190) =
      [(57350, 2), (57351, 2), (57352, 2)])

/-- Fully split scalar CSR row 143191, above 713281. -/
theorem row_143191 : ordinaryPi (FullData.A.row (143191 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 713281) := ⟨Elkies28.K28Z009.datum938.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143191 : Fin 149155) 713281
    Elkies28.K28Z009.datum938.translatedRoot Elkies28.K28Z009.datum939.translatedRoot Elkies28.K28Z009.datum940.translatedRoot
    Elkies28.K28Z009.datum938.exponent Elkies28.K28Z009.datum939.exponent Elkies28.K28Z009.datum940.exponent
    Elkies28.K28Z009.datum938.root Elkies28.K28Z009.datum939.root Elkies28.K28Z009.datum940.root
    57355 57356 57357
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum938 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum938 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum938 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum938 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum938 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum939 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum939 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum939 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum939 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum939 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum940 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum940 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum940 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57357, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143191) =
      [(57355, 2), (57356, 2), (57357, 2)])

/-- Fully split scalar CSR row 143192, above 713351. -/
theorem row_143192 : ordinaryPi (FullData.A.row (143192 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 713351) := ⟨Elkies28.K28Z009.datum944.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143192 : Fin 149155) 713351
    Elkies28.K28Z009.datum944.translatedRoot Elkies28.K28Z009.datum945.translatedRoot Elkies28.K28Z009.datum946.translatedRoot
    Elkies28.K28Z009.datum944.exponent Elkies28.K28Z009.datum945.exponent Elkies28.K28Z009.datum946.exponent
    Elkies28.K28Z009.datum944.root Elkies28.K28Z009.datum945.root Elkies28.K28Z009.datum946.root
    57361 57362 57363
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum944 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum944 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum944 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum944 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum944 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum945 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum945 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum945 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum945 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum945 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum946 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum946 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum946 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum946 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum946 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57363, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143192) =
      [(57361, 2), (57362, 2), (57363, 2)])

/-- Fully split scalar CSR row 143193, above 713381. -/
theorem row_143193 : ordinaryPi (FullData.A.row (143193 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 713381) := ⟨Elkies28.K28Z009.datum949.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143193 : Fin 149155) 713381
    Elkies28.K28Z009.datum949.translatedRoot Elkies28.K28Z009.datum950.translatedRoot Elkies28.K28Z009.datum951.translatedRoot
    Elkies28.K28Z009.datum949.exponent Elkies28.K28Z009.datum950.exponent Elkies28.K28Z009.datum951.exponent
    Elkies28.K28Z009.datum949.root Elkies28.K28Z009.datum950.root Elkies28.K28Z009.datum951.root
    57366 57367 57368
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum949 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum949 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum949 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum949 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum949 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57366, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum950 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum950 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum950 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum950 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum950 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57367, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum951 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum951 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum951 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum951 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum951 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57368, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143193) =
      [(57366, 2), (57367, 2), (57368, 2)])

/-- Fully split scalar CSR row 143194, above 713477. -/
theorem row_143194 : ordinaryPi (FullData.A.row (143194 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 713477) := ⟨Elkies28.K28Z009.datum954.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143194 : Fin 149155) 713477
    Elkies28.K28Z009.datum954.translatedRoot Elkies28.K28Z009.datum955.translatedRoot Elkies28.K28Z009.datum956.translatedRoot
    Elkies28.K28Z009.datum954.exponent Elkies28.K28Z009.datum955.exponent Elkies28.K28Z009.datum956.exponent
    Elkies28.K28Z009.datum954.root Elkies28.K28Z009.datum955.root Elkies28.K28Z009.datum956.root
    57371 57372 57373
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum954 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum954 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum954 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum954 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum954 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum955 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum955 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum955 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum955 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum955 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum956 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum956 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum956 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum956 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum956 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57373, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143194) =
      [(57371, 2), (57372, 2), (57373, 2)])

/-- Fully split scalar CSR row 143195, above 713491. -/
theorem row_143195 : ordinaryPi (FullData.A.row (143195 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 713491) := ⟨Elkies28.K28Z009.datum957.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143195 : Fin 149155) 713491
    Elkies28.K28Z009.datum957.translatedRoot Elkies28.K28Z009.datum958.translatedRoot Elkies28.K28Z009.datum959.translatedRoot
    Elkies28.K28Z009.datum957.exponent Elkies28.K28Z009.datum958.exponent Elkies28.K28Z009.datum959.exponent
    Elkies28.K28Z009.datum957.root Elkies28.K28Z009.datum958.root Elkies28.K28Z009.datum959.root
    57374 57375 57376
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum957 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum957 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum957 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum957 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum957 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum958 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum958 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum958 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum958 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum958 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum959 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum959 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum959 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum959 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum959 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57376, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143195) =
      [(57374, 2), (57375, 2), (57376, 2)])

/-- Fully split scalar CSR row 143196, above 713501. -/
theorem row_143196 : ordinaryPi (FullData.A.row (143196 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 713501) := ⟨Elkies28.K28Z009.datum961.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143196 : Fin 149155) 713501
    Elkies28.K28Z009.datum961.translatedRoot Elkies28.K28Z009.datum962.translatedRoot Elkies28.K28Z009.datum963.translatedRoot
    Elkies28.K28Z009.datum961.exponent Elkies28.K28Z009.datum962.exponent Elkies28.K28Z009.datum963.exponent
    Elkies28.K28Z009.datum961.root Elkies28.K28Z009.datum962.root Elkies28.K28Z009.datum963.root
    57378 57379 57380
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum961 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum961 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum961 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum962 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum962 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum962 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum963 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum963 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum963 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57380, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143196) =
      [(57378, 2), (57379, 2), (57380, 2)])

/-- Fully split scalar CSR row 143197, above 713569. -/
theorem row_143197 : ordinaryPi (FullData.A.row (143197 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 713569) := ⟨Elkies28.K28Z009.datum967.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143197 : Fin 149155) 713569
    Elkies28.K28Z009.datum967.translatedRoot Elkies28.K28Z009.datum968.translatedRoot Elkies28.K28Z009.datum969.translatedRoot
    Elkies28.K28Z009.datum967.exponent Elkies28.K28Z009.datum968.exponent Elkies28.K28Z009.datum969.exponent
    Elkies28.K28Z009.datum967.root Elkies28.K28Z009.datum968.root Elkies28.K28Z009.datum969.root
    57384 57385 57386
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum967 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum967 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum967 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum967 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum967 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum968 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum968 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum968 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum968 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum968 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum969 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum969 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum969 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum969 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum969 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57386, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143197) =
      [(57384, 2), (57385, 2), (57386, 2)])

/-- Fully split scalar CSR row 143198, above 713737. -/
theorem row_143198 : ordinaryPi (FullData.A.row (143198 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 713737) := ⟨Elkies28.K28Z009.datum975.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143198 : Fin 149155) 713737
    Elkies28.K28Z009.datum975.translatedRoot Elkies28.K28Z009.datum976.translatedRoot Elkies28.K28Z009.datum977.translatedRoot
    Elkies28.K28Z009.datum975.exponent Elkies28.K28Z009.datum976.exponent Elkies28.K28Z009.datum977.exponent
    Elkies28.K28Z009.datum975.root Elkies28.K28Z009.datum976.root Elkies28.K28Z009.datum977.root
    57392 57393 57394
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum975 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum975 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum975 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum975 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum975 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum976 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum976 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum976 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum976 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum976 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum977 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum977 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum977 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57394, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143198) =
      [(57392, 2), (57393, 2), (57394, 2)])

/-- Fully split scalar CSR row 143199, above 713747. -/
theorem row_143199 : ordinaryPi (FullData.A.row (143199 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 713747) := ⟨Elkies28.K28Z009.datum979.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143199 : Fin 149155) 713747
    Elkies28.K28Z009.datum979.translatedRoot Elkies28.K28Z009.datum980.translatedRoot Elkies28.K28Z009.datum981.translatedRoot
    Elkies28.K28Z009.datum979.exponent Elkies28.K28Z009.datum980.exponent Elkies28.K28Z009.datum981.exponent
    Elkies28.K28Z009.datum979.root Elkies28.K28Z009.datum980.root Elkies28.K28Z009.datum981.root
    57396 57397 57398
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum979 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum979 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum979 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum980 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum980 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum980 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum980 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum980 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum981 ∈ Elkies28.K28C286.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum981 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum981 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum981 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum981 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57398, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143199) =
      [(57396, 2), (57397, 2), (57398, 2)])

/-- Fully split scalar CSR row 143200, above 713771. -/
theorem row_143200 : ordinaryPi (FullData.A.row (143200 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 713771) := ⟨Elkies28.K28Z009.datum983.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143200 : Fin 149155) 713771
    Elkies28.K28Z009.datum983.translatedRoot Elkies28.K28Z009.datum984.translatedRoot Elkies28.K28Z009.datum985.translatedRoot
    Elkies28.K28Z009.datum983.exponent Elkies28.K28Z009.datum984.exponent Elkies28.K28Z009.datum985.exponent
    Elkies28.K28Z009.datum983.root Elkies28.K28Z009.datum984.root Elkies28.K28Z009.datum985.root
    57400 57401 57402
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum983 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum983 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum983 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum983 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum983 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum984 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum984 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum984 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum984 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum984 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum985 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum985 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum985 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum985 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum985 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57402, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143200) =
      [(57400, 2), (57401, 2), (57402, 2)])

/-- Fully split scalar CSR row 143201, above 713827. -/
theorem row_143201 : ordinaryPi (FullData.A.row (143201 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 713827) := ⟨Elkies28.K28Z009.datum987.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143201 : Fin 149155) 713827
    Elkies28.K28Z009.datum987.translatedRoot Elkies28.K28Z009.datum988.translatedRoot Elkies28.K28Z009.datum989.translatedRoot
    Elkies28.K28Z009.datum987.exponent Elkies28.K28Z009.datum988.exponent Elkies28.K28Z009.datum989.exponent
    Elkies28.K28Z009.datum987.root Elkies28.K28Z009.datum988.root Elkies28.K28Z009.datum989.root
    57404 57405 57406
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum987 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum987 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum987 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum988 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum988 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum988 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum988 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum988 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum989 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum989 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum989 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum989 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum989 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57406, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143201) =
      [(57404, 2), (57405, 2), (57406, 2)])

/-- Fully split scalar CSR row 143202, above 713927. -/
theorem row_143202 : ordinaryPi (FullData.A.row (143202 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 713927) := ⟨Elkies28.K28Z009.datum995.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143202 : Fin 149155) 713927
    Elkies28.K28Z009.datum995.translatedRoot Elkies28.K28Z009.datum996.translatedRoot Elkies28.K28Z009.datum997.translatedRoot
    Elkies28.K28Z009.datum995.exponent Elkies28.K28Z009.datum996.exponent Elkies28.K28Z009.datum997.exponent
    Elkies28.K28Z009.datum995.root Elkies28.K28Z009.datum996.root Elkies28.K28Z009.datum997.root
    57412 57413 57414
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum995 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum995 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum995 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum995 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum995 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57412, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum996 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum996 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum996 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum996 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum996 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57413, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum997 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum997 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum997 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum997 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum997 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57414, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143202) =
      [(57412, 2), (57413, 2), (57414, 2)])

/-- Fully split scalar CSR row 143203, above 713941. -/
theorem row_143203 : ordinaryPi (FullData.A.row (143203 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 713941) := ⟨Elkies28.K28Z009.datum998.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143203 : Fin 149155) 713941
    Elkies28.K28Z009.datum998.translatedRoot Elkies28.K28Z009.datum999.translatedRoot Elkies28.K28Z010.datum000.translatedRoot
    Elkies28.K28Z009.datum998.exponent Elkies28.K28Z009.datum999.exponent Elkies28.K28Z010.datum000.exponent
    Elkies28.K28Z009.datum998.root Elkies28.K28Z009.datum999.root Elkies28.K28Z010.datum000.root
    57415 57416 57417
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum998 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum998 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum998 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum999 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum999 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum999 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum000 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum000 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum000 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57417, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143203) =
      [(57415, 2), (57416, 2), (57417, 2)])

/-- Fully split scalar CSR row 143204, above 713957. -/
theorem row_143204 : ordinaryPi (FullData.A.row (143204 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 713957) := ⟨Elkies28.K28Z010.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143204 : Fin 149155) 713957
    Elkies28.K28Z010.datum001.translatedRoot Elkies28.K28Z010.datum002.translatedRoot Elkies28.K28Z010.datum003.translatedRoot
    Elkies28.K28Z010.datum001.exponent Elkies28.K28Z010.datum002.exponent Elkies28.K28Z010.datum003.exponent
    Elkies28.K28Z010.datum001.root Elkies28.K28Z010.datum002.root Elkies28.K28Z010.datum003.root
    57418 57419 57420
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum001 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum001 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum001 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum002 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum002 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum002 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum003 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum003 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum003 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57420, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143204) =
      [(57418, 2), (57419, 2), (57420, 2)])

/-- Fully split scalar CSR row 143205, above 713981. -/
theorem row_143205 : ordinaryPi (FullData.A.row (143205 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 713981) := ⟨Elkies28.K28Z010.datum004.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143205 : Fin 149155) 713981
    Elkies28.K28Z010.datum004.translatedRoot Elkies28.K28Z010.datum005.translatedRoot Elkies28.K28Z010.datum006.translatedRoot
    Elkies28.K28Z010.datum004.exponent Elkies28.K28Z010.datum005.exponent Elkies28.K28Z010.datum006.exponent
    Elkies28.K28Z010.datum004.root Elkies28.K28Z010.datum005.root Elkies28.K28Z010.datum006.root
    57421 57422 57423
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum004 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum004 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum004 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum005 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum005 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum005 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57422, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum006 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum006 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum006 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57423, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143205) =
      [(57421, 2), (57422, 2), (57423, 2)])

/-- Fully split scalar CSR row 143206, above 714037. -/
theorem row_143206 : ordinaryPi (FullData.A.row (143206 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 714037) := ⟨Elkies28.K28Z010.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143206 : Fin 149155) 714037
    Elkies28.K28Z010.datum009.translatedRoot Elkies28.K28Z010.datum010.translatedRoot Elkies28.K28Z010.datum011.translatedRoot
    Elkies28.K28Z010.datum009.exponent Elkies28.K28Z010.datum010.exponent Elkies28.K28Z010.datum011.exponent
    Elkies28.K28Z010.datum009.root Elkies28.K28Z010.datum010.root Elkies28.K28Z010.datum011.root
    57426 57427 57428
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum009 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum009 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum009 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum010 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum010 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum010 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum011 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum011 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum011 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57428, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143206) =
      [(57426, 2), (57427, 2), (57428, 2)])

/-- Fully split scalar CSR row 143207, above 714199. -/
theorem row_143207 : ordinaryPi (FullData.A.row (143207 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 714199) := ⟨Elkies28.K28Z010.datum017.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143207 : Fin 149155) 714199
    Elkies28.K28Z010.datum017.translatedRoot Elkies28.K28Z010.datum018.translatedRoot Elkies28.K28Z010.datum019.translatedRoot
    Elkies28.K28Z010.datum017.exponent Elkies28.K28Z010.datum018.exponent Elkies28.K28Z010.datum019.exponent
    Elkies28.K28Z010.datum017.root Elkies28.K28Z010.datum018.root Elkies28.K28Z010.datum019.root
    57434 57435 57436
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum017 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum017 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum017 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57434, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum018 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum018 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum018 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum019 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum019 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum019 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57436, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143207) =
      [(57434, 2), (57435, 2), (57436, 2)])

/-- Fully split scalar CSR row 143208, above 714257. -/
theorem row_143208 : ordinaryPi (FullData.A.row (143208 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 714257) := ⟨Elkies28.K28Z010.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143208 : Fin 149155) 714257
    Elkies28.K28Z010.datum022.translatedRoot Elkies28.K28Z010.datum023.translatedRoot Elkies28.K28Z010.datum024.translatedRoot
    Elkies28.K28Z010.datum022.exponent Elkies28.K28Z010.datum023.exponent Elkies28.K28Z010.datum024.exponent
    Elkies28.K28Z010.datum022.root Elkies28.K28Z010.datum023.root Elkies28.K28Z010.datum024.root
    57439 57440 57441
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum022 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum022 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum022 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum023 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum023 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum023 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum024 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum024 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum024 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57441, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143208) =
      [(57439, 2), (57440, 2), (57441, 2)])

/-- Fully split scalar CSR row 143209, above 714361. -/
theorem row_143209 : ordinaryPi (FullData.A.row (143209 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 714361) := ⟨Elkies28.K28Z010.datum027.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143209 : Fin 149155) 714361
    Elkies28.K28Z010.datum027.translatedRoot Elkies28.K28Z010.datum028.translatedRoot Elkies28.K28Z010.datum029.translatedRoot
    Elkies28.K28Z010.datum027.exponent Elkies28.K28Z010.datum028.exponent Elkies28.K28Z010.datum029.exponent
    Elkies28.K28Z010.datum027.root Elkies28.K28Z010.datum028.root Elkies28.K28Z010.datum029.root
    57444 57445 57446
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum027 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum027 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum027 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum028 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum028 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum028 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum029 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum029 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum029 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57446, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143209) =
      [(57444, 2), (57445, 2), (57446, 2)])

/-- Fully split scalar CSR row 143210, above 714377. -/
theorem row_143210 : ordinaryPi (FullData.A.row (143210 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 714377) := ⟨Elkies28.K28Z010.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143210 : Fin 149155) 714377
    Elkies28.K28Z010.datum030.translatedRoot Elkies28.K28Z010.datum031.translatedRoot Elkies28.K28Z010.datum032.translatedRoot
    Elkies28.K28Z010.datum030.exponent Elkies28.K28Z010.datum031.exponent Elkies28.K28Z010.datum032.exponent
    Elkies28.K28Z010.datum030.root Elkies28.K28Z010.datum031.root Elkies28.K28Z010.datum032.root
    57447 57448 57449
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum030 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum030 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum030 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum031 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum031 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum031 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum032 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum032 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum032 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57449, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143210) =
      [(57447, 2), (57448, 2), (57449, 2)])

/-- Fully split scalar CSR row 143211, above 714509. -/
theorem row_143211 : ordinaryPi (FullData.A.row (143211 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 714509) := ⟨Elkies28.K28Z010.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143211 : Fin 149155) 714509
    Elkies28.K28Z010.datum035.translatedRoot Elkies28.K28Z010.datum036.translatedRoot Elkies28.K28Z010.datum037.translatedRoot
    Elkies28.K28Z010.datum035.exponent Elkies28.K28Z010.datum036.exponent Elkies28.K28Z010.datum037.exponent
    Elkies28.K28Z010.datum035.root Elkies28.K28Z010.datum036.root Elkies28.K28Z010.datum037.root
    57452 57453 57454
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum035 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum035 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum035 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum036 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum036 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum036 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum037 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum037 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum037 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57454, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143211) =
      [(57452, 2), (57453, 2), (57454, 2)])

/-- Fully split scalar CSR row 143212, above 714557. -/
theorem row_143212 : ordinaryPi (FullData.A.row (143212 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 714557) := ⟨Elkies28.K28Z010.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143212 : Fin 149155) 714557
    Elkies28.K28Z010.datum041.translatedRoot Elkies28.K28Z010.datum042.translatedRoot Elkies28.K28Z010.datum043.translatedRoot
    Elkies28.K28Z010.datum041.exponent Elkies28.K28Z010.datum042.exponent Elkies28.K28Z010.datum043.exponent
    Elkies28.K28Z010.datum041.root Elkies28.K28Z010.datum042.root Elkies28.K28Z010.datum043.root
    57458 57459 57460
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum041 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum041 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum041 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum042 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum042 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum042 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum043 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum043 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum043 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57460, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143212) =
      [(57458, 2), (57459, 2), (57460, 2)])

/-- Fully split scalar CSR row 143213, above 714619. -/
theorem row_143213 : ordinaryPi (FullData.A.row (143213 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 714619) := ⟨Elkies28.K28Z010.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143213 : Fin 149155) 714619
    Elkies28.K28Z010.datum046.translatedRoot Elkies28.K28Z010.datum047.translatedRoot Elkies28.K28Z010.datum048.translatedRoot
    Elkies28.K28Z010.datum046.exponent Elkies28.K28Z010.datum047.exponent Elkies28.K28Z010.datum048.exponent
    Elkies28.K28Z010.datum046.root Elkies28.K28Z010.datum047.root Elkies28.K28Z010.datum048.root
    57463 57464 57465
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum046 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum046 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum046 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum047 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum047 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum047 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum048 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum048 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum048 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57465, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143213) =
      [(57463, 2), (57464, 2), (57465, 2)])

/-- Fully split scalar CSR row 143214, above 714773. -/
theorem row_143214 : ordinaryPi (FullData.A.row (143214 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 714773) := ⟨Elkies28.K28Z010.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143214 : Fin 149155) 714773
    Elkies28.K28Z010.datum050.translatedRoot Elkies28.K28Z010.datum051.translatedRoot Elkies28.K28Z010.datum052.translatedRoot
    Elkies28.K28Z010.datum050.exponent Elkies28.K28Z010.datum051.exponent Elkies28.K28Z010.datum052.exponent
    Elkies28.K28Z010.datum050.root Elkies28.K28Z010.datum051.root Elkies28.K28Z010.datum052.root
    57467 57468 57469
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum050 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum050 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum050 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum051 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum051 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum051 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum052 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum052 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum052 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57469, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143214) =
      [(57467, 2), (57468, 2), (57469, 2)])

/-- Fully split scalar CSR row 143215, above 714797. -/
theorem row_143215 : ordinaryPi (FullData.A.row (143215 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 714797) := ⟨Elkies28.K28Z010.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143215 : Fin 149155) 714797
    Elkies28.K28Z010.datum054.translatedRoot Elkies28.K28Z010.datum055.translatedRoot Elkies28.K28Z010.datum056.translatedRoot
    Elkies28.K28Z010.datum054.exponent Elkies28.K28Z010.datum055.exponent Elkies28.K28Z010.datum056.exponent
    Elkies28.K28Z010.datum054.root Elkies28.K28Z010.datum055.root Elkies28.K28Z010.datum056.root
    57471 57472 57473
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum054 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum054 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum054 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum055 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum055 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum055 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum056 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum056 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum056 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57473, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143215) =
      [(57471, 2), (57472, 2), (57473, 2)])

/-- Fully split scalar CSR row 143216, above 714919. -/
theorem row_143216 : ordinaryPi (FullData.A.row (143216 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 714919) := ⟨Elkies28.K28Z010.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143216 : Fin 149155) 714919
    Elkies28.K28Z010.datum067.translatedRoot Elkies28.K28Z010.datum068.translatedRoot Elkies28.K28Z010.datum069.translatedRoot
    Elkies28.K28Z010.datum067.exponent Elkies28.K28Z010.datum068.exponent Elkies28.K28Z010.datum069.exponent
    Elkies28.K28Z010.datum067.root Elkies28.K28Z010.datum068.root Elkies28.K28Z010.datum069.root
    57484 57485 57486
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum067 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum067 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum067 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum068 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum068 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum068 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum069 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum069 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum069 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57486, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143216) =
      [(57484, 2), (57485, 2), (57486, 2)])

/-- Fully split scalar CSR row 143217, above 715153. -/
theorem row_143217 : ordinaryPi (FullData.A.row (143217 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 715153) := ⟨Elkies28.K28Z010.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143217 : Fin 149155) 715153
    Elkies28.K28Z010.datum082.translatedRoot Elkies28.K28Z010.datum083.translatedRoot Elkies28.K28Z010.datum084.translatedRoot
    Elkies28.K28Z010.datum082.exponent Elkies28.K28Z010.datum083.exponent Elkies28.K28Z010.datum084.exponent
    Elkies28.K28Z010.datum082.root Elkies28.K28Z010.datum083.root Elkies28.K28Z010.datum084.root
    57499 57500 57501
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum082 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum082 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum082 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum083 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum083 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum083 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum084 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum084 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum084 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57501, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143217) =
      [(57499, 2), (57500, 2), (57501, 2)])

/-- Fully split scalar CSR row 143218, above 715171. -/
theorem row_143218 : ordinaryPi (FullData.A.row (143218 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 715171) := ⟨Elkies28.K28Z010.datum086.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143218 : Fin 149155) 715171
    Elkies28.K28Z010.datum086.translatedRoot Elkies28.K28Z010.datum087.translatedRoot Elkies28.K28Z010.datum088.translatedRoot
    Elkies28.K28Z010.datum086.exponent Elkies28.K28Z010.datum087.exponent Elkies28.K28Z010.datum088.exponent
    Elkies28.K28Z010.datum086.root Elkies28.K28Z010.datum087.root Elkies28.K28Z010.datum088.root
    57503 57504 57505
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum086 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum086 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum086 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum087 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum087 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum087 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum088 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum088 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum088 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57505, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143218) =
      [(57503, 2), (57504, 2), (57505, 2)])

/-- Fully split scalar CSR row 143219, above 715397. -/
theorem row_143219 : ordinaryPi (FullData.A.row (143219 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 715397) := ⟨Elkies28.K28Z010.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143219 : Fin 149155) 715397
    Elkies28.K28Z010.datum098.translatedRoot Elkies28.K28Z010.datum099.translatedRoot Elkies28.K28Z010.datum100.translatedRoot
    Elkies28.K28Z010.datum098.exponent Elkies28.K28Z010.datum099.exponent Elkies28.K28Z010.datum100.exponent
    Elkies28.K28Z010.datum098.root Elkies28.K28Z010.datum099.root Elkies28.K28Z010.datum100.root
    57515 57516 57517
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum098 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum098 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum098 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum099 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum099 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum099 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum100 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum100 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum100 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57517, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143219) =
      [(57515, 2), (57516, 2), (57517, 2)])

/-- Fully split scalar CSR row 143220, above 715441. -/
theorem row_143220 : ordinaryPi (FullData.A.row (143220 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 715441) := ⟨Elkies28.K28Z010.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143220 : Fin 149155) 715441
    Elkies28.K28Z010.datum103.translatedRoot Elkies28.K28Z010.datum104.translatedRoot Elkies28.K28Z010.datum105.translatedRoot
    Elkies28.K28Z010.datum103.exponent Elkies28.K28Z010.datum104.exponent Elkies28.K28Z010.datum105.exponent
    Elkies28.K28Z010.datum103.root Elkies28.K28Z010.datum104.root Elkies28.K28Z010.datum105.root
    57520 57521 57522
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum103 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum103 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum103 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum104 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum104 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum104 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum105 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum105 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum105 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57522, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143220) =
      [(57520, 2), (57521, 2), (57522, 2)])

/-- Fully split scalar CSR row 143221, above 715579. -/
theorem row_143221 : ordinaryPi (FullData.A.row (143221 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 715579) := ⟨Elkies28.K28Z010.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143221 : Fin 149155) 715579
    Elkies28.K28Z010.datum114.translatedRoot Elkies28.K28Z010.datum115.translatedRoot Elkies28.K28Z010.datum116.translatedRoot
    Elkies28.K28Z010.datum114.exponent Elkies28.K28Z010.datum115.exponent Elkies28.K28Z010.datum116.exponent
    Elkies28.K28Z010.datum114.root Elkies28.K28Z010.datum115.root Elkies28.K28Z010.datum116.root
    57531 57532 57533
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum114 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum114 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum114 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum115 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum115 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum115 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum116 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum116 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum116 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57533, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143221) =
      [(57531, 2), (57532, 2), (57533, 2)])

/-- Fully split scalar CSR row 143222, above 715777. -/
theorem row_143222 : ordinaryPi (FullData.A.row (143222 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 715777) := ⟨Elkies28.K28Z010.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143222 : Fin 149155) 715777
    Elkies28.K28Z010.datum122.translatedRoot Elkies28.K28Z010.datum123.translatedRoot Elkies28.K28Z010.datum124.translatedRoot
    Elkies28.K28Z010.datum122.exponent Elkies28.K28Z010.datum123.exponent Elkies28.K28Z010.datum124.exponent
    Elkies28.K28Z010.datum122.root Elkies28.K28Z010.datum123.root Elkies28.K28Z010.datum124.root
    57539 57540 57541
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum122 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum122 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum122 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum123 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum123 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum123 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum124 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum124 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum124 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57541, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143222) =
      [(57539, 2), (57540, 2), (57541, 2)])

/-- Fully split scalar CSR row 143223, above 715889. -/
theorem row_143223 : ordinaryPi (FullData.A.row (143223 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 715889) := ⟨Elkies28.K28Z010.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143223 : Fin 149155) 715889
    Elkies28.K28Z010.datum132.translatedRoot Elkies28.K28Z010.datum133.translatedRoot Elkies28.K28Z010.datum134.translatedRoot
    Elkies28.K28Z010.datum132.exponent Elkies28.K28Z010.datum133.exponent Elkies28.K28Z010.datum134.exponent
    Elkies28.K28Z010.datum132.root Elkies28.K28Z010.datum133.root Elkies28.K28Z010.datum134.root
    57549 57550 57551
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum132 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum132 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum132 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum133 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum133 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum133 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum134 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum134 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum134 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57551, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143223) =
      [(57549, 2), (57550, 2), (57551, 2)])

/-- Fully split scalar CSR row 143224, above 715903. -/
theorem row_143224 : ordinaryPi (FullData.A.row (143224 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 715903) := ⟨Elkies28.K28Z010.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143224 : Fin 149155) 715903
    Elkies28.K28Z010.datum135.translatedRoot Elkies28.K28Z010.datum136.translatedRoot Elkies28.K28Z010.datum137.translatedRoot
    Elkies28.K28Z010.datum135.exponent Elkies28.K28Z010.datum136.exponent Elkies28.K28Z010.datum137.exponent
    Elkies28.K28Z010.datum135.root Elkies28.K28Z010.datum136.root Elkies28.K28Z010.datum137.root
    57552 57553 57554
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum135 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum135 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum135 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum136 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum136 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum136 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum137 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum137 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum137 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57554, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143224) =
      [(57552, 2), (57553, 2), (57554, 2)])

/-- Fully split scalar CSR row 143225, above 715909. -/
theorem row_143225 : ordinaryPi (FullData.A.row (143225 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 715909) := ⟨Elkies28.K28Z010.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143225 : Fin 149155) 715909
    Elkies28.K28Z010.datum138.translatedRoot Elkies28.K28Z010.datum139.translatedRoot Elkies28.K28Z010.datum140.translatedRoot
    Elkies28.K28Z010.datum138.exponent Elkies28.K28Z010.datum139.exponent Elkies28.K28Z010.datum140.exponent
    Elkies28.K28Z010.datum138.root Elkies28.K28Z010.datum139.root Elkies28.K28Z010.datum140.root
    57555 57556 57557
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum138 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum138 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum138 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum139 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum139 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum139 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum140 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum140 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum140 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57557, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143225) =
      [(57555, 2), (57556, 2), (57557, 2)])

/-- Fully split scalar CSR row 143226, above 715919. -/
theorem row_143226 : ordinaryPi (FullData.A.row (143226 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 715919) := ⟨Elkies28.K28Z010.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143226 : Fin 149155) 715919
    Elkies28.K28Z010.datum141.translatedRoot Elkies28.K28Z010.datum142.translatedRoot Elkies28.K28Z010.datum143.translatedRoot
    Elkies28.K28Z010.datum141.exponent Elkies28.K28Z010.datum142.exponent Elkies28.K28Z010.datum143.exponent
    Elkies28.K28Z010.datum141.root Elkies28.K28Z010.datum142.root Elkies28.K28Z010.datum143.root
    57558 57559 57560
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum141 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum141 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum141 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum142 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum142 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum142 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum143 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum143 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum143 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57560, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143226) =
      [(57558, 2), (57559, 2), (57560, 2)])

/-- Fully split scalar CSR row 143227, above 715927. -/
theorem row_143227 : ordinaryPi (FullData.A.row (143227 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 715927) := ⟨Elkies28.K28Z010.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143227 : Fin 149155) 715927
    Elkies28.K28Z010.datum144.translatedRoot Elkies28.K28Z010.datum145.translatedRoot Elkies28.K28Z010.datum146.translatedRoot
    Elkies28.K28Z010.datum144.exponent Elkies28.K28Z010.datum145.exponent Elkies28.K28Z010.datum146.exponent
    Elkies28.K28Z010.datum144.root Elkies28.K28Z010.datum145.root Elkies28.K28Z010.datum146.root
    57561 57562 57563
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum144 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum144 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum144 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum145 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum145 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum145 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum146 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum146 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum146 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57563, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143227) =
      [(57561, 2), (57562, 2), (57563, 2)])

/-- Fully split scalar CSR row 143228, above 715961. -/
theorem row_143228 : ordinaryPi (FullData.A.row (143228 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 715961) := ⟨Elkies28.K28Z010.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143228 : Fin 149155) 715961
    Elkies28.K28Z010.datum148.translatedRoot Elkies28.K28Z010.datum149.translatedRoot Elkies28.K28Z010.datum150.translatedRoot
    Elkies28.K28Z010.datum148.exponent Elkies28.K28Z010.datum149.exponent Elkies28.K28Z010.datum150.exponent
    Elkies28.K28Z010.datum148.root Elkies28.K28Z010.datum149.root Elkies28.K28Z010.datum150.root
    57565 57566 57567
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum148 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum148 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum148 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum149 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum149 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum149 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum150 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum150 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum150 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57567, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143228) =
      [(57565, 2), (57566, 2), (57567, 2)])

/-- Fully split scalar CSR row 143229, above 715991. -/
theorem row_143229 : ordinaryPi (FullData.A.row (143229 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 715991) := ⟨Elkies28.K28Z010.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143229 : Fin 149155) 715991
    Elkies28.K28Z010.datum153.translatedRoot Elkies28.K28Z010.datum154.translatedRoot Elkies28.K28Z010.datum155.translatedRoot
    Elkies28.K28Z010.datum153.exponent Elkies28.K28Z010.datum154.exponent Elkies28.K28Z010.datum155.exponent
    Elkies28.K28Z010.datum153.root Elkies28.K28Z010.datum154.root Elkies28.K28Z010.datum155.root
    57570 57571 57572
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum153 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum153 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum153 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum154 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum154 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum154 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum155 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum155 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum155 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57572, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143229) =
      [(57570, 2), (57571, 2), (57572, 2)])

/-- Fully split scalar CSR row 143230, above 716087. -/
theorem row_143230 : ordinaryPi (FullData.A.row (143230 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 716087) := ⟨Elkies28.K28Z010.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143230 : Fin 149155) 716087
    Elkies28.K28Z010.datum158.translatedRoot Elkies28.K28Z010.datum159.translatedRoot Elkies28.K28Z010.datum160.translatedRoot
    Elkies28.K28Z010.datum158.exponent Elkies28.K28Z010.datum159.exponent Elkies28.K28Z010.datum160.exponent
    Elkies28.K28Z010.datum158.root Elkies28.K28Z010.datum159.root Elkies28.K28Z010.datum160.root
    57575 57576 57577
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum158 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum158 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum158 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum159 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum159 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum159 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum160 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum160 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum160 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57577, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143230) =
      [(57575, 2), (57576, 2), (57577, 2)])

/-- Fully split scalar CSR row 143231, above 716123. -/
theorem row_143231 : ordinaryPi (FullData.A.row (143231 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 716123) := ⟨Elkies28.K28Z010.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143231 : Fin 149155) 716123
    Elkies28.K28Z010.datum162.translatedRoot Elkies28.K28Z010.datum163.translatedRoot Elkies28.K28Z010.datum164.translatedRoot
    Elkies28.K28Z010.datum162.exponent Elkies28.K28Z010.datum163.exponent Elkies28.K28Z010.datum164.exponent
    Elkies28.K28Z010.datum162.root Elkies28.K28Z010.datum163.root Elkies28.K28Z010.datum164.root
    57579 57580 57581
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum162 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum162 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum162 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum163 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum163 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum163 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum164 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum164 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum164 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57581, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143231) =
      [(57579, 2), (57580, 2), (57581, 2)])

/-- Fully split scalar CSR row 143232, above 716257. -/
theorem row_143232 : ordinaryPi (FullData.A.row (143232 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 716257) := ⟨Elkies28.K28Z010.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143232 : Fin 149155) 716257
    Elkies28.K28Z010.datum168.translatedRoot Elkies28.K28Z010.datum169.translatedRoot Elkies28.K28Z010.datum170.translatedRoot
    Elkies28.K28Z010.datum168.exponent Elkies28.K28Z010.datum169.exponent Elkies28.K28Z010.datum170.exponent
    Elkies28.K28Z010.datum168.root Elkies28.K28Z010.datum169.root Elkies28.K28Z010.datum170.root
    57585 57586 57587
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum168 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum168 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum168 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum169 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum169 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum169 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum170 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum170 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum170 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57587, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143232) =
      [(57585, 2), (57586, 2), (57587, 2)])

/-- Fully split scalar CSR row 143233, above 716291. -/
theorem row_143233 : ordinaryPi (FullData.A.row (143233 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 716291) := ⟨Elkies28.K28Z010.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143233 : Fin 149155) 716291
    Elkies28.K28Z010.datum171.translatedRoot Elkies28.K28Z010.datum172.translatedRoot Elkies28.K28Z010.datum173.translatedRoot
    Elkies28.K28Z010.datum171.exponent Elkies28.K28Z010.datum172.exponent Elkies28.K28Z010.datum173.exponent
    Elkies28.K28Z010.datum171.root Elkies28.K28Z010.datum172.root Elkies28.K28Z010.datum173.root
    57588 57589 57590
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum171 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum171 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum171 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57588, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum172 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum172 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum172 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum173 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum173 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum173 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57590, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143233) =
      [(57588, 2), (57589, 2), (57590, 2)])

/-- Fully split scalar CSR row 143234, above 716299. -/
theorem row_143234 : ordinaryPi (FullData.A.row (143234 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 716299) := ⟨Elkies28.K28Z010.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143234 : Fin 149155) 716299
    Elkies28.K28Z010.datum174.translatedRoot Elkies28.K28Z010.datum175.translatedRoot Elkies28.K28Z010.datum176.translatedRoot
    Elkies28.K28Z010.datum174.exponent Elkies28.K28Z010.datum175.exponent Elkies28.K28Z010.datum176.exponent
    Elkies28.K28Z010.datum174.root Elkies28.K28Z010.datum175.root Elkies28.K28Z010.datum176.root
    57591 57592 57593
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum174 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum174 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum174 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum175 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum175 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum175 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum176 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum176 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum176 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57593, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143234) =
      [(57591, 2), (57592, 2), (57593, 2)])

/-- Fully split scalar CSR row 143235, above 716399. -/
theorem row_143235 : ordinaryPi (FullData.A.row (143235 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 716399) := ⟨Elkies28.K28Z010.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143235 : Fin 149155) 716399
    Elkies28.K28Z010.datum179.translatedRoot Elkies28.K28Z010.datum180.translatedRoot Elkies28.K28Z010.datum181.translatedRoot
    Elkies28.K28Z010.datum179.exponent Elkies28.K28Z010.datum180.exponent Elkies28.K28Z010.datum181.exponent
    Elkies28.K28Z010.datum179.root Elkies28.K28Z010.datum180.root Elkies28.K28Z010.datum181.root
    57596 57597 57598
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum179 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum179 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum179 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum180 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum180 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum180 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum181 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum181 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum181 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57598, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143235) =
      [(57596, 2), (57597, 2), (57598, 2)])

/-- Fully split scalar CSR row 143236, above 716413. -/
theorem row_143236 : ordinaryPi (FullData.A.row (143236 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 716413) := ⟨Elkies28.K28Z010.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143236 : Fin 149155) 716413
    Elkies28.K28Z010.datum182.translatedRoot Elkies28.K28Z010.datum183.translatedRoot Elkies28.K28Z010.datum184.translatedRoot
    Elkies28.K28Z010.datum182.exponent Elkies28.K28Z010.datum183.exponent Elkies28.K28Z010.datum184.exponent
    Elkies28.K28Z010.datum182.root Elkies28.K28Z010.datum183.root Elkies28.K28Z010.datum184.root
    57599 57600 57601
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum182 ∈ Elkies28.K28C287.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum182 ∈ Elkies28.K28T00N035.rawData := by
        rw [Elkies28.K28T00N035.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum182 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum183 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum183 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum183 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57600, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum184 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum184 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum184 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57601, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143236) =
      [(57599, 2), (57600, 2), (57601, 2)])

/-- Fully split scalar CSR row 143237, above 716693. -/
theorem row_143237 : ordinaryPi (FullData.A.row (143237 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 716693) := ⟨Elkies28.K28Z010.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143237 : Fin 149155) 716693
    Elkies28.K28Z010.datum199.translatedRoot Elkies28.K28Z010.datum200.translatedRoot Elkies28.K28Z010.datum201.translatedRoot
    Elkies28.K28Z010.datum199.exponent Elkies28.K28Z010.datum200.exponent Elkies28.K28Z010.datum201.exponent
    Elkies28.K28Z010.datum199.root Elkies28.K28Z010.datum200.root Elkies28.K28Z010.datum201.root
    57616 57617 57618
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum199 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum199 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum199 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum200 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum200 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum200 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57617, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum201 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum201 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum201 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57618, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143237) =
      [(57616, 2), (57617, 2), (57618, 2)])

/-- Fully split scalar CSR row 143238, above 716713. -/
theorem row_143238 : ordinaryPi (FullData.A.row (143238 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 716713) := ⟨Elkies28.K28Z010.datum202.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143238 : Fin 149155) 716713
    Elkies28.K28Z010.datum202.translatedRoot Elkies28.K28Z010.datum203.translatedRoot Elkies28.K28Z010.datum204.translatedRoot
    Elkies28.K28Z010.datum202.exponent Elkies28.K28Z010.datum203.exponent Elkies28.K28Z010.datum204.exponent
    Elkies28.K28Z010.datum202.root Elkies28.K28Z010.datum203.root Elkies28.K28Z010.datum204.root
    57619 57620 57621
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum202 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum202 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum202 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum203 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum203 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum203 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum204 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum204 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum204 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57621, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143238) =
      [(57619, 2), (57620, 2), (57621, 2)])

/-- Fully split scalar CSR row 143239, above 716741. -/
theorem row_143239 : ordinaryPi (FullData.A.row (143239 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 716741) := ⟨Elkies28.K28Z010.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143239 : Fin 149155) 716741
    Elkies28.K28Z010.datum206.translatedRoot Elkies28.K28Z010.datum207.translatedRoot Elkies28.K28Z010.datum208.translatedRoot
    Elkies28.K28Z010.datum206.exponent Elkies28.K28Z010.datum207.exponent Elkies28.K28Z010.datum208.exponent
    Elkies28.K28Z010.datum206.root Elkies28.K28Z010.datum207.root Elkies28.K28Z010.datum208.root
    57623 57624 57625
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum206 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum206 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum206 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum207 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum207 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum207 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum208 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum208 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum208 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57625, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143239) =
      [(57623, 2), (57624, 2), (57625, 2)])

/-- Fully split scalar CSR row 143240, above 716819. -/
theorem row_143240 : ordinaryPi (FullData.A.row (143240 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 716819) := ⟨Elkies28.K28Z010.datum211.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143240 : Fin 149155) 716819
    Elkies28.K28Z010.datum211.translatedRoot Elkies28.K28Z010.datum212.translatedRoot Elkies28.K28Z010.datum213.translatedRoot
    Elkies28.K28Z010.datum211.exponent Elkies28.K28Z010.datum212.exponent Elkies28.K28Z010.datum213.exponent
    Elkies28.K28Z010.datum211.root Elkies28.K28Z010.datum212.root Elkies28.K28Z010.datum213.root
    57628 57629 57630
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum211 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum211 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum211 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum212 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum212 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum212 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum213 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum213 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum213 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57630, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143240) =
      [(57628, 2), (57629, 2), (57630, 2)])

/-- Fully split scalar CSR row 143241, above 716897. -/
theorem row_143241 : ordinaryPi (FullData.A.row (143241 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 716897) := ⟨Elkies28.K28Z010.datum216.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143241 : Fin 149155) 716897
    Elkies28.K28Z010.datum216.translatedRoot Elkies28.K28Z010.datum217.translatedRoot Elkies28.K28Z010.datum218.translatedRoot
    Elkies28.K28Z010.datum216.exponent Elkies28.K28Z010.datum217.exponent Elkies28.K28Z010.datum218.exponent
    Elkies28.K28Z010.datum216.root Elkies28.K28Z010.datum217.root Elkies28.K28Z010.datum218.root
    57633 57634 57635
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum216 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum216 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum216 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum217 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum217 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum217 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum218 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum218 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum218 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57635, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143241) =
      [(57633, 2), (57634, 2), (57635, 2)])

/-- Fully split scalar CSR row 143242, above 717047. -/
theorem row_143242 : ordinaryPi (FullData.A.row (143242 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 717047) := ⟨Elkies28.K28Z010.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143242 : Fin 149155) 717047
    Elkies28.K28Z010.datum224.translatedRoot Elkies28.K28Z010.datum225.translatedRoot Elkies28.K28Z010.datum226.translatedRoot
    Elkies28.K28Z010.datum224.exponent Elkies28.K28Z010.datum225.exponent Elkies28.K28Z010.datum226.exponent
    Elkies28.K28Z010.datum224.root Elkies28.K28Z010.datum225.root Elkies28.K28Z010.datum226.root
    57641 57642 57643
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum224 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum224 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum224 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum225 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum225 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum225 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum226 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum226 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum226 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57643, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143242) =
      [(57641, 2), (57642, 2), (57643, 2)])

/-- Fully split scalar CSR row 143243, above 717127. -/
theorem row_143243 : ordinaryPi (FullData.A.row (143243 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 717127) := ⟨Elkies28.K28Z010.datum231.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143243 : Fin 149155) 717127
    Elkies28.K28Z010.datum231.translatedRoot Elkies28.K28Z010.datum232.translatedRoot Elkies28.K28Z010.datum233.translatedRoot
    Elkies28.K28Z010.datum231.exponent Elkies28.K28Z010.datum232.exponent Elkies28.K28Z010.datum233.exponent
    Elkies28.K28Z010.datum231.root Elkies28.K28Z010.datum232.root Elkies28.K28Z010.datum233.root
    57648 57649 57650
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum231 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum231 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum231 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum232 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum232 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum232 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum233 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum233 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum233 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57650, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143243) =
      [(57648, 2), (57649, 2), (57650, 2)])

/-- Fully split scalar CSR row 143244, above 717229. -/
theorem row_143244 : ordinaryPi (FullData.A.row (143244 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 717229) := ⟨Elkies28.K28Z010.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143244 : Fin 149155) 717229
    Elkies28.K28Z010.datum236.translatedRoot Elkies28.K28Z010.datum237.translatedRoot Elkies28.K28Z010.datum238.translatedRoot
    Elkies28.K28Z010.datum236.exponent Elkies28.K28Z010.datum237.exponent Elkies28.K28Z010.datum238.exponent
    Elkies28.K28Z010.datum236.root Elkies28.K28Z010.datum237.root Elkies28.K28Z010.datum238.root
    57653 57654 57655
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum236 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum236 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum236 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum237 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum237 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum237 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum238 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum238 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum238 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57655, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143244) =
      [(57653, 2), (57654, 2), (57655, 2)])

/-- Fully split scalar CSR row 143245, above 717331. -/
theorem row_143245 : ordinaryPi (FullData.A.row (143245 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 717331) := ⟨Elkies28.K28Z010.datum242.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143245 : Fin 149155) 717331
    Elkies28.K28Z010.datum242.translatedRoot Elkies28.K28Z010.datum243.translatedRoot Elkies28.K28Z010.datum244.translatedRoot
    Elkies28.K28Z010.datum242.exponent Elkies28.K28Z010.datum243.exponent Elkies28.K28Z010.datum244.exponent
    Elkies28.K28Z010.datum242.root Elkies28.K28Z010.datum243.root Elkies28.K28Z010.datum244.root
    57659 57660 57661
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum242 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum242 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum242 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum243 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum243 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum243 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum244 ∈ Elkies28.K28C288.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum244 ∈ Elkies28.K28T00N036.rawData := by
        rw [Elkies28.K28T00N036.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum244 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨57661, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143245) =
      [(57659, 2), (57660, 2), (57661, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
