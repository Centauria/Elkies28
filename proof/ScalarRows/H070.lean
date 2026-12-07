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
/-- Fully split scalar CSR row 140646, above 505481. -/
theorem row_140646 : ordinaryPi (FullData.A.row (140646 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 505481) := ⟨Elkies28.K28Q061.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140646 : Fin 149155) 505481
    Elkies28.K28Q061.datum026.translatedRoot Elkies28.K28Q061.datum027.translatedRoot Elkies28.K28Q061.datum028.translatedRoot
    Elkies28.K28Q061.datum026.exponent Elkies28.K28Q061.datum027.exponent Elkies28.K28Q061.datum028.exponent
    Elkies28.K28Q061.datum026.root Elkies28.K28Q061.datum027.root Elkies28.K28Q061.datum028.root
    41843 41844 41845
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum026 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum026 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum026 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum027 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum027 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum027 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum028 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum028 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum028 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41845, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140646) =
      [(41843, 2), (41844, 2), (41845, 2)])

/-- Fully split scalar CSR row 140647, above 505523. -/
theorem row_140647 : ordinaryPi (FullData.A.row (140647 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 505523) := ⟨Elkies28.K28Q061.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140647 : Fin 149155) 505523
    Elkies28.K28Q061.datum031.translatedRoot Elkies28.K28Q061.datum032.translatedRoot Elkies28.K28Q061.datum033.translatedRoot
    Elkies28.K28Q061.datum031.exponent Elkies28.K28Q061.datum032.exponent Elkies28.K28Q061.datum033.exponent
    Elkies28.K28Q061.datum031.root Elkies28.K28Q061.datum032.root Elkies28.K28Q061.datum033.root
    41848 41849 41850
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum031 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum031 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum031 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum032 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum032 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum032 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum033 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum033 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum033 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41850, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140647) =
      [(41848, 2), (41849, 2), (41850, 2)])

/-- Fully split scalar CSR row 140648, above 505663. -/
theorem row_140648 : ordinaryPi (FullData.A.row (140648 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 505663) := ⟨Elkies28.K28Q061.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140648 : Fin 149155) 505663
    Elkies28.K28Q061.datum041.translatedRoot Elkies28.K28Q061.datum042.translatedRoot Elkies28.K28Q061.datum043.translatedRoot
    Elkies28.K28Q061.datum041.exponent Elkies28.K28Q061.datum042.exponent Elkies28.K28Q061.datum043.exponent
    Elkies28.K28Q061.datum041.root Elkies28.K28Q061.datum042.root Elkies28.K28Q061.datum043.root
    41858 41859 41860
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum041 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum041 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum041 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum042 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum042 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum042 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum043 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum043 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum043 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41860, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140648) =
      [(41858, 2), (41859, 2), (41860, 2)])

/-- Fully split scalar CSR row 140649, above 505969. -/
theorem row_140649 : ordinaryPi (FullData.A.row (140649 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 505969) := ⟨Elkies28.K28Q061.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140649 : Fin 149155) 505969
    Elkies28.K28Q061.datum056.translatedRoot Elkies28.K28Q061.datum057.translatedRoot Elkies28.K28Q061.datum058.translatedRoot
    Elkies28.K28Q061.datum056.exponent Elkies28.K28Q061.datum057.exponent Elkies28.K28Q061.datum058.exponent
    Elkies28.K28Q061.datum056.root Elkies28.K28Q061.datum057.root Elkies28.K28Q061.datum058.root
    41873 41874 41875
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum056 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum056 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum056 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum057 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum057 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum057 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum058 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum058 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum058 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41875, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140649) =
      [(41873, 2), (41874, 2), (41875, 2)])

/-- Fully split scalar CSR row 140650, above 506269. -/
theorem row_140650 : ordinaryPi (FullData.A.row (140650 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 506269) := ⟨Elkies28.K28Q061.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140650 : Fin 149155) 506269
    Elkies28.K28Q061.datum067.translatedRoot Elkies28.K28Q061.datum068.translatedRoot Elkies28.K28Q061.datum069.translatedRoot
    Elkies28.K28Q061.datum067.exponent Elkies28.K28Q061.datum068.exponent Elkies28.K28Q061.datum069.exponent
    Elkies28.K28Q061.datum067.root Elkies28.K28Q061.datum068.root Elkies28.K28Q061.datum069.root
    41884 41885 41886
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum067 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum067 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum067 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum068 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum068 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum068 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum069 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum069 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum069 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41886, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140650) =
      [(41884, 2), (41885, 2), (41886, 2)])

/-- Fully split scalar CSR row 140651, above 506393. -/
theorem row_140651 : ordinaryPi (FullData.A.row (140651 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 506393) := ⟨Elkies28.K28Q061.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140651 : Fin 149155) 506393
    Elkies28.K28Q061.datum076.translatedRoot Elkies28.K28Q061.datum077.translatedRoot Elkies28.K28Q061.datum078.translatedRoot
    Elkies28.K28Q061.datum076.exponent Elkies28.K28Q061.datum077.exponent Elkies28.K28Q061.datum078.exponent
    Elkies28.K28Q061.datum076.root Elkies28.K28Q061.datum077.root Elkies28.K28Q061.datum078.root
    41893 41894 41895
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum076 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum076 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum076 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum077 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum077 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum077 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum078 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum078 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum078 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41895, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140651) =
      [(41893, 2), (41894, 2), (41895, 2)])

/-- Fully split scalar CSR row 140652, above 506461. -/
theorem row_140652 : ordinaryPi (FullData.A.row (140652 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 506461) := ⟨Elkies28.K28Q061.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140652 : Fin 149155) 506461
    Elkies28.K28Q061.datum082.translatedRoot Elkies28.K28Q061.datum083.translatedRoot Elkies28.K28Q061.datum084.translatedRoot
    Elkies28.K28Q061.datum082.exponent Elkies28.K28Q061.datum083.exponent Elkies28.K28Q061.datum084.exponent
    Elkies28.K28Q061.datum082.root Elkies28.K28Q061.datum083.root Elkies28.K28Q061.datum084.root
    41899 41900 41901
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum082 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum082 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum082 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum083 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum083 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum083 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum084 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum084 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum084 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41901, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140652) =
      [(41899, 2), (41900, 2), (41901, 2)])

/-- Fully split scalar CSR row 140653, above 506563. -/
theorem row_140653 : ordinaryPi (FullData.A.row (140653 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 506563) := ⟨Elkies28.K28Q061.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140653 : Fin 149155) 506563
    Elkies28.K28Q061.datum087.translatedRoot Elkies28.K28Q061.datum088.translatedRoot Elkies28.K28Q061.datum089.translatedRoot
    Elkies28.K28Q061.datum087.exponent Elkies28.K28Q061.datum088.exponent Elkies28.K28Q061.datum089.exponent
    Elkies28.K28Q061.datum087.root Elkies28.K28Q061.datum088.root Elkies28.K28Q061.datum089.root
    41904 41905 41906
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum087 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum087 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum087 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum088 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum088 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum088 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum089 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum089 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum089 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41906, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140653) =
      [(41904, 2), (41905, 2), (41906, 2)])

/-- Fully split scalar CSR row 140654, above 506609. -/
theorem row_140654 : ordinaryPi (FullData.A.row (140654 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 506609) := ⟨Elkies28.K28Q061.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140654 : Fin 149155) 506609
    Elkies28.K28Q061.datum092.translatedRoot Elkies28.K28Q061.datum093.translatedRoot Elkies28.K28Q061.datum094.translatedRoot
    Elkies28.K28Q061.datum092.exponent Elkies28.K28Q061.datum093.exponent Elkies28.K28Q061.datum094.exponent
    Elkies28.K28Q061.datum092.root Elkies28.K28Q061.datum093.root Elkies28.K28Q061.datum094.root
    41909 41910 41911
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum092 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum092 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum092 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum093 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum093 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum093 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum094 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum094 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum094 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41911, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140654) =
      [(41909, 2), (41910, 2), (41911, 2)])

/-- Fully split scalar CSR row 140655, above 506663. -/
theorem row_140655 : ordinaryPi (FullData.A.row (140655 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 506663) := ⟨Elkies28.K28Q061.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140655 : Fin 149155) 506663
    Elkies28.K28Q061.datum097.translatedRoot Elkies28.K28Q061.datum098.translatedRoot Elkies28.K28Q061.datum099.translatedRoot
    Elkies28.K28Q061.datum097.exponent Elkies28.K28Q061.datum098.exponent Elkies28.K28Q061.datum099.exponent
    Elkies28.K28Q061.datum097.root Elkies28.K28Q061.datum098.root Elkies28.K28Q061.datum099.root
    41914 41915 41916
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum097 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum097 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum097 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41914, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum098 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum098 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum098 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum099 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum099 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum099 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41916, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140655) =
      [(41914, 2), (41915, 2), (41916, 2)])

/-- Fully split scalar CSR row 140656, above 506687. -/
theorem row_140656 : ordinaryPi (FullData.A.row (140656 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 506687) := ⟨Elkies28.K28Q061.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140656 : Fin 149155) 506687
    Elkies28.K28Q061.datum101.translatedRoot Elkies28.K28Q061.datum102.translatedRoot Elkies28.K28Q061.datum103.translatedRoot
    Elkies28.K28Q061.datum101.exponent Elkies28.K28Q061.datum102.exponent Elkies28.K28Q061.datum103.exponent
    Elkies28.K28Q061.datum101.root Elkies28.K28Q061.datum102.root Elkies28.K28Q061.datum103.root
    41918 41919 41920
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum101 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum101 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum101 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum102 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum102 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum102 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41919, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum103 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum103 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum103 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41920, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140656) =
      [(41918, 2), (41919, 2), (41920, 2)])

/-- Fully split scalar CSR row 140657, above 506731. -/
theorem row_140657 : ordinaryPi (FullData.A.row (140657 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 506731) := ⟨Elkies28.K28Q061.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140657 : Fin 149155) 506731
    Elkies28.K28Q061.datum106.translatedRoot Elkies28.K28Q061.datum107.translatedRoot Elkies28.K28Q061.datum108.translatedRoot
    Elkies28.K28Q061.datum106.exponent Elkies28.K28Q061.datum107.exponent Elkies28.K28Q061.datum108.exponent
    Elkies28.K28Q061.datum106.root Elkies28.K28Q061.datum107.root Elkies28.K28Q061.datum108.root
    41923 41924 41925
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum106 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum106 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum106 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum107 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum107 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum107 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum108 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum108 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum108 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41925, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140657) =
      [(41923, 2), (41924, 2), (41925, 2)])

/-- Fully split scalar CSR row 140658, above 506911. -/
theorem row_140658 : ordinaryPi (FullData.A.row (140658 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 506911) := ⟨Elkies28.K28Q061.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140658 : Fin 149155) 506911
    Elkies28.K28Q061.datum116.translatedRoot Elkies28.K28Q061.datum117.translatedRoot Elkies28.K28Q061.datum118.translatedRoot
    Elkies28.K28Q061.datum116.exponent Elkies28.K28Q061.datum117.exponent Elkies28.K28Q061.datum118.exponent
    Elkies28.K28Q061.datum116.root Elkies28.K28Q061.datum117.root Elkies28.K28Q061.datum118.root
    41933 41934 41935
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum116 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum116 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum116 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum117 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum117 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum117 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum118 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum118 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum118 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41935, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140658) =
      [(41933, 2), (41934, 2), (41935, 2)])

/-- Fully split scalar CSR row 140659, above 506963. -/
theorem row_140659 : ordinaryPi (FullData.A.row (140659 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 506963) := ⟨Elkies28.K28Q061.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140659 : Fin 149155) 506963
    Elkies28.K28Q061.datum120.translatedRoot Elkies28.K28Q061.datum121.translatedRoot Elkies28.K28Q061.datum122.translatedRoot
    Elkies28.K28Q061.datum120.exponent Elkies28.K28Q061.datum121.exponent Elkies28.K28Q061.datum122.exponent
    Elkies28.K28Q061.datum120.root Elkies28.K28Q061.datum121.root Elkies28.K28Q061.datum122.root
    41937 41938 41939
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum120 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum120 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum120 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum121 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum121 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum121 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41938, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum122 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum122 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum122 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41939, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140659) =
      [(41937, 2), (41938, 2), (41939, 2)])

/-- Fully split scalar CSR row 140660, above 507113. -/
theorem row_140660 : ordinaryPi (FullData.A.row (140660 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 507113) := ⟨Elkies28.K28Q061.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140660 : Fin 149155) 507113
    Elkies28.K28Q061.datum130.translatedRoot Elkies28.K28Q061.datum131.translatedRoot Elkies28.K28Q061.datum132.translatedRoot
    Elkies28.K28Q061.datum130.exponent Elkies28.K28Q061.datum131.exponent Elkies28.K28Q061.datum132.exponent
    Elkies28.K28Q061.datum130.root Elkies28.K28Q061.datum131.root Elkies28.K28Q061.datum132.root
    41947 41948 41949
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum130 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum130 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum130 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum131 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum131 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum131 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum132 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum132 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum132 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41949, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140660) =
      [(41947, 2), (41948, 2), (41949, 2)])

/-- Fully split scalar CSR row 140661, above 507137. -/
theorem row_140661 : ordinaryPi (FullData.A.row (140661 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 507137) := ⟨Elkies28.K28Q061.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140661 : Fin 149155) 507137
    Elkies28.K28Q061.datum134.translatedRoot Elkies28.K28Q061.datum135.translatedRoot Elkies28.K28Q061.datum136.translatedRoot
    Elkies28.K28Q061.datum134.exponent Elkies28.K28Q061.datum135.exponent Elkies28.K28Q061.datum136.exponent
    Elkies28.K28Q061.datum134.root Elkies28.K28Q061.datum135.root Elkies28.K28Q061.datum136.root
    41951 41952 41953
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum134 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum134 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum134 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum135 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum135 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum135 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum136 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum136 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum136 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41953, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140661) =
      [(41951, 2), (41952, 2), (41953, 2)])

/-- Fully split scalar CSR row 140662, above 507289. -/
theorem row_140662 : ordinaryPi (FullData.A.row (140662 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 507289) := ⟨Elkies28.K28Q061.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140662 : Fin 149155) 507289
    Elkies28.K28Q061.datum141.translatedRoot Elkies28.K28Q061.datum142.translatedRoot Elkies28.K28Q061.datum143.translatedRoot
    Elkies28.K28Q061.datum141.exponent Elkies28.K28Q061.datum142.exponent Elkies28.K28Q061.datum143.exponent
    Elkies28.K28Q061.datum141.root Elkies28.K28Q061.datum142.root Elkies28.K28Q061.datum143.root
    41958 41959 41960
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum141 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum141 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum141 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum142 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum142 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum142 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum143 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum143 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum143 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41960, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140662) =
      [(41958, 2), (41959, 2), (41960, 2)])

/-- Fully split scalar CSR row 140663, above 507347. -/
theorem row_140663 : ordinaryPi (FullData.A.row (140663 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 507347) := ⟨Elkies28.K28Q061.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140663 : Fin 149155) 507347
    Elkies28.K28Q061.datum146.translatedRoot Elkies28.K28Q061.datum147.translatedRoot Elkies28.K28Q061.datum148.translatedRoot
    Elkies28.K28Q061.datum146.exponent Elkies28.K28Q061.datum147.exponent Elkies28.K28Q061.datum148.exponent
    Elkies28.K28Q061.datum146.root Elkies28.K28Q061.datum147.root Elkies28.K28Q061.datum148.root
    41963 41964 41965
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum146 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum146 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum146 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum147 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum147 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum147 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum148 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum148 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum148 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41965, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140663) =
      [(41963, 2), (41964, 2), (41965, 2)])

/-- Fully split scalar CSR row 140664, above 507383. -/
theorem row_140664 : ordinaryPi (FullData.A.row (140664 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 507383) := ⟨Elkies28.K28Q061.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140664 : Fin 149155) 507383
    Elkies28.K28Q061.datum150.translatedRoot Elkies28.K28Q061.datum151.translatedRoot Elkies28.K28Q061.datum152.translatedRoot
    Elkies28.K28Q061.datum150.exponent Elkies28.K28Q061.datum151.exponent Elkies28.K28Q061.datum152.exponent
    Elkies28.K28Q061.datum150.root Elkies28.K28Q061.datum151.root Elkies28.K28Q061.datum152.root
    41967 41968 41969
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum150 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum150 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum150 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum151 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum151 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum151 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum152 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum152 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum152 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41969, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140664) =
      [(41967, 2), (41968, 2), (41969, 2)])

/-- Fully split scalar CSR row 140665, above 507557. -/
theorem row_140665 : ordinaryPi (FullData.A.row (140665 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 507557) := ⟨Elkies28.K28Q061.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140665 : Fin 149155) 507557
    Elkies28.K28Q061.datum158.translatedRoot Elkies28.K28Q061.datum159.translatedRoot Elkies28.K28Q061.datum160.translatedRoot
    Elkies28.K28Q061.datum158.exponent Elkies28.K28Q061.datum159.exponent Elkies28.K28Q061.datum160.exponent
    Elkies28.K28Q061.datum158.root Elkies28.K28Q061.datum159.root Elkies28.K28Q061.datum160.root
    41975 41976 41977
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum158 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum158 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum158 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41975, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum159 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum159 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum159 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum160 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum160 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum160 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41977, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140665) =
      [(41975, 2), (41976, 2), (41977, 2)])

/-- Fully split scalar CSR row 140666, above 507599. -/
theorem row_140666 : ordinaryPi (FullData.A.row (140666 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 507599) := ⟨Elkies28.K28Q061.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140666 : Fin 149155) 507599
    Elkies28.K28Q061.datum164.translatedRoot Elkies28.K28Q061.datum165.translatedRoot Elkies28.K28Q061.datum166.translatedRoot
    Elkies28.K28Q061.datum164.exponent Elkies28.K28Q061.datum165.exponent Elkies28.K28Q061.datum166.exponent
    Elkies28.K28Q061.datum164.root Elkies28.K28Q061.datum165.root Elkies28.K28Q061.datum166.root
    41981 41982 41983
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum164 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum164 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum164 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum165 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum165 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum165 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum166 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum166 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum166 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41983, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140666) =
      [(41981, 2), (41982, 2), (41983, 2)])

/-- Fully split scalar CSR row 140667, above 507697. -/
theorem row_140667 : ordinaryPi (FullData.A.row (140667 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 507697) := ⟨Elkies28.K28Q061.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140667 : Fin 149155) 507697
    Elkies28.K28Q061.datum172.translatedRoot Elkies28.K28Q061.datum173.translatedRoot Elkies28.K28Q061.datum174.translatedRoot
    Elkies28.K28Q061.datum172.exponent Elkies28.K28Q061.datum173.exponent Elkies28.K28Q061.datum174.exponent
    Elkies28.K28Q061.datum172.root Elkies28.K28Q061.datum173.root Elkies28.K28Q061.datum174.root
    41989 41990 41991
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum172 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum172 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum172 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41989, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum173 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum173 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum173 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41990, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum174 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum174 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum174 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41991, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140667) =
      [(41989, 2), (41990, 2), (41991, 2)])

/-- Fully split scalar CSR row 140668, above 507713. -/
theorem row_140668 : ordinaryPi (FullData.A.row (140668 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 507713) := ⟨Elkies28.K28Q061.datum175.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140668 : Fin 149155) 507713
    Elkies28.K28Q061.datum175.translatedRoot Elkies28.K28Q061.datum176.translatedRoot Elkies28.K28Q061.datum177.translatedRoot
    Elkies28.K28Q061.datum175.exponent Elkies28.K28Q061.datum176.exponent Elkies28.K28Q061.datum177.exponent
    Elkies28.K28Q061.datum175.root Elkies28.K28Q061.datum176.root Elkies28.K28Q061.datum177.root
    41992 41993 41994
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum175 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum175 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum175 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum176 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum176 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum176 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum177 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum177 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum177 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41994, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140668) =
      [(41992, 2), (41993, 2), (41994, 2)])

/-- Fully split scalar CSR row 140669, above 507827. -/
theorem row_140669 : ordinaryPi (FullData.A.row (140669 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 507827) := ⟨Elkies28.K28Q061.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140669 : Fin 149155) 507827
    Elkies28.K28Q061.datum184.translatedRoot Elkies28.K28Q061.datum185.translatedRoot Elkies28.K28Q061.datum186.translatedRoot
    Elkies28.K28Q061.datum184.exponent Elkies28.K28Q061.datum185.exponent Elkies28.K28Q061.datum186.exponent
    Elkies28.K28Q061.datum184.root Elkies28.K28Q061.datum185.root Elkies28.K28Q061.datum186.root
    42001 42002 42003
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum184 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum184 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum184 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum185 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum185 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum185 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum186 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum186 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum186 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42003, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140669) =
      [(42001, 2), (42002, 2), (42003, 2)])

/-- Fully split scalar CSR row 140670, above 507839. -/
theorem row_140670 : ordinaryPi (FullData.A.row (140670 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 507839) := ⟨Elkies28.K28Q061.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140670 : Fin 149155) 507839
    Elkies28.K28Q061.datum187.translatedRoot Elkies28.K28Q061.datum188.translatedRoot Elkies28.K28Q061.datum189.translatedRoot
    Elkies28.K28Q061.datum187.exponent Elkies28.K28Q061.datum188.exponent Elkies28.K28Q061.datum189.exponent
    Elkies28.K28Q061.datum187.root Elkies28.K28Q061.datum188.root Elkies28.K28Q061.datum189.root
    42004 42005 42006
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum187 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum187 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum187 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum188 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum188 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum188 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum189 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum189 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum189 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42006, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140670) =
      [(42004, 2), (42005, 2), (42006, 2)])

/-- Fully split scalar CSR row 140671, above 507961. -/
theorem row_140671 : ordinaryPi (FullData.A.row (140671 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 507961) := ⟨Elkies28.K28Q061.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140671 : Fin 149155) 507961
    Elkies28.K28Q061.datum195.translatedRoot Elkies28.K28Q061.datum196.translatedRoot Elkies28.K28Q061.datum197.translatedRoot
    Elkies28.K28Q061.datum195.exponent Elkies28.K28Q061.datum196.exponent Elkies28.K28Q061.datum197.exponent
    Elkies28.K28Q061.datum195.root Elkies28.K28Q061.datum196.root Elkies28.K28Q061.datum197.root
    42012 42013 42014
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum195 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum195 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum195 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum196 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum196 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum196 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum197 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum197 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum197 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42014, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140671) =
      [(42012, 2), (42013, 2), (42014, 2)])

/-- Fully split scalar CSR row 140672, above 508033. -/
theorem row_140672 : ordinaryPi (FullData.A.row (140672 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 508033) := ⟨Elkies28.K28Q061.datum201.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140672 : Fin 149155) 508033
    Elkies28.K28Q061.datum201.translatedRoot Elkies28.K28Q061.datum202.translatedRoot Elkies28.K28Q061.datum203.translatedRoot
    Elkies28.K28Q061.datum201.exponent Elkies28.K28Q061.datum202.exponent Elkies28.K28Q061.datum203.exponent
    Elkies28.K28Q061.datum201.root Elkies28.K28Q061.datum202.root Elkies28.K28Q061.datum203.root
    42018 42019 42020
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum201 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum201 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum201 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum202 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum202 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum202 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum203 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum203 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum203 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42020, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140672) =
      [(42018, 2), (42019, 2), (42020, 2)])

/-- Fully split scalar CSR row 140673, above 508103. -/
theorem row_140673 : ordinaryPi (FullData.A.row (140673 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 508103) := ⟨Elkies28.K28Q061.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140673 : Fin 149155) 508103
    Elkies28.K28Q061.datum206.translatedRoot Elkies28.K28Q061.datum207.translatedRoot Elkies28.K28Q061.datum208.translatedRoot
    Elkies28.K28Q061.datum206.exponent Elkies28.K28Q061.datum207.exponent Elkies28.K28Q061.datum208.exponent
    Elkies28.K28Q061.datum206.root Elkies28.K28Q061.datum207.root Elkies28.K28Q061.datum208.root
    42023 42024 42025
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum206 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum206 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum206 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum207 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum207 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum207 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum208 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum208 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum208 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42025, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140673) =
      [(42023, 2), (42024, 2), (42025, 2)])

/-- Fully split scalar CSR row 140674, above 508129. -/
theorem row_140674 : ordinaryPi (FullData.A.row (140674 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 508129) := ⟨Elkies28.K28Q061.datum209.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140674 : Fin 149155) 508129
    Elkies28.K28Q061.datum209.translatedRoot Elkies28.K28Q061.datum210.translatedRoot Elkies28.K28Q061.datum211.translatedRoot
    Elkies28.K28Q061.datum209.exponent Elkies28.K28Q061.datum210.exponent Elkies28.K28Q061.datum211.exponent
    Elkies28.K28Q061.datum209.root Elkies28.K28Q061.datum210.root Elkies28.K28Q061.datum211.root
    42026 42027 42028
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum209 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum209 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum209 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42026, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum210 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum210 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum210 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum211 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum211 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum211 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42028, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140674) =
      [(42026, 2), (42027, 2), (42028, 2)])

/-- Fully split scalar CSR row 140675, above 508259. -/
theorem row_140675 : ordinaryPi (FullData.A.row (140675 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 508259) := ⟨Elkies28.K28Q061.datum214.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140675 : Fin 149155) 508259
    Elkies28.K28Q061.datum214.translatedRoot Elkies28.K28Q061.datum215.translatedRoot Elkies28.K28Q061.datum216.translatedRoot
    Elkies28.K28Q061.datum214.exponent Elkies28.K28Q061.datum215.exponent Elkies28.K28Q061.datum216.exponent
    Elkies28.K28Q061.datum214.root Elkies28.K28Q061.datum215.root Elkies28.K28Q061.datum216.root
    42031 42032 42033
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum214 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum214 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum214 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum215 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum215 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum215 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum216 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum216 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum216 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42033, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140675) =
      [(42031, 2), (42032, 2), (42033, 2)])

/-- Fully split scalar CSR row 140676, above 508271. -/
theorem row_140676 : ordinaryPi (FullData.A.row (140676 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 508271) := ⟨Elkies28.K28Q061.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140676 : Fin 149155) 508271
    Elkies28.K28Q061.datum217.translatedRoot Elkies28.K28Q061.datum218.translatedRoot Elkies28.K28Q061.datum219.translatedRoot
    Elkies28.K28Q061.datum217.exponent Elkies28.K28Q061.datum218.exponent Elkies28.K28Q061.datum219.exponent
    Elkies28.K28Q061.datum217.root Elkies28.K28Q061.datum218.root Elkies28.K28Q061.datum219.root
    42034 42035 42036
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum217 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum217 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum217 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum218 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum218 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum218 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42035, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum219 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum219 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum219 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42036, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140676) =
      [(42034, 2), (42035, 2), (42036, 2)])

/-- Fully split scalar CSR row 140677, above 508327. -/
theorem row_140677 : ordinaryPi (FullData.A.row (140677 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 508327) := ⟨Elkies28.K28Q061.datum223.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140677 : Fin 149155) 508327
    Elkies28.K28Q061.datum223.translatedRoot Elkies28.K28Q061.datum224.translatedRoot Elkies28.K28Q061.datum225.translatedRoot
    Elkies28.K28Q061.datum223.exponent Elkies28.K28Q061.datum224.exponent Elkies28.K28Q061.datum225.exponent
    Elkies28.K28Q061.datum223.root Elkies28.K28Q061.datum224.root Elkies28.K28Q061.datum225.root
    42040 42041 42042
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum223 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum223 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum223 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42040, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum224 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum224 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum224 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42041, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum225 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum225 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum225 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42042, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140677) =
      [(42040, 2), (42041, 2), (42042, 2)])

/-- Fully split scalar CSR row 140678, above 508549. -/
theorem row_140678 : ordinaryPi (FullData.A.row (140678 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 508549) := ⟨Elkies28.K28Q061.datum230.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140678 : Fin 149155) 508549
    Elkies28.K28Q061.datum230.translatedRoot Elkies28.K28Q061.datum231.translatedRoot Elkies28.K28Q061.datum232.translatedRoot
    Elkies28.K28Q061.datum230.exponent Elkies28.K28Q061.datum231.exponent Elkies28.K28Q061.datum232.exponent
    Elkies28.K28Q061.datum230.root Elkies28.K28Q061.datum231.root Elkies28.K28Q061.datum232.root
    42047 42048 42049
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum230 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum230 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum230 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum231 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum231 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum231 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum232 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum232 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum232 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42049, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140678) =
      [(42047, 2), (42048, 2), (42049, 2)])

/-- Fully split scalar CSR row 140679, above 508577. -/
theorem row_140679 : ordinaryPi (FullData.A.row (140679 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 508577) := ⟨Elkies28.K28Q061.datum234.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140679 : Fin 149155) 508577
    Elkies28.K28Q061.datum234.translatedRoot Elkies28.K28Q061.datum235.translatedRoot Elkies28.K28Q061.datum236.translatedRoot
    Elkies28.K28Q061.datum234.exponent Elkies28.K28Q061.datum235.exponent Elkies28.K28Q061.datum236.exponent
    Elkies28.K28Q061.datum234.root Elkies28.K28Q061.datum235.root Elkies28.K28Q061.datum236.root
    42051 42052 42053
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum234 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum234 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum234 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum235 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum235 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum235 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum236 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum236 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum236 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42053, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140679) =
      [(42051, 2), (42052, 2), (42053, 2)])

/-- Fully split scalar CSR row 140680, above 508901. -/
theorem row_140680 : ordinaryPi (FullData.A.row (140680 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 508901) := ⟨Elkies28.K28Q061.datum247.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140680 : Fin 149155) 508901
    Elkies28.K28Q061.datum247.translatedRoot Elkies28.K28Q061.datum248.translatedRoot Elkies28.K28Q061.datum249.translatedRoot
    Elkies28.K28Q061.datum247.exponent Elkies28.K28Q061.datum248.exponent Elkies28.K28Q061.datum249.exponent
    Elkies28.K28Q061.datum247.root Elkies28.K28Q061.datum248.root Elkies28.K28Q061.datum249.root
    42064 42065 42066
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum247 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum247 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum247 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum248 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum248 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum248 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum249 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum249 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum249 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42066, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140680) =
      [(42064, 2), (42065, 2), (42066, 2)])

/-- Fully split scalar CSR row 140681, above 508951. -/
theorem row_140681 : ordinaryPi (FullData.A.row (140681 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 508951) := ⟨Elkies28.K28Q061.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140681 : Fin 149155) 508951
    Elkies28.K28Q061.datum254.translatedRoot Elkies28.K28Q061.datum255.translatedRoot Elkies28.K28Q061.datum256.translatedRoot
    Elkies28.K28Q061.datum254.exponent Elkies28.K28Q061.datum255.exponent Elkies28.K28Q061.datum256.exponent
    Elkies28.K28Q061.datum254.root Elkies28.K28Q061.datum255.root Elkies28.K28Q061.datum256.root
    42071 42072 42073
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum254 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum254 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum254 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum255 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum255 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum255 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum256 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum256 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum256 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42073, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140681) =
      [(42071, 2), (42072, 2), (42073, 2)])

/-- Fully split scalar CSR row 140682, above 508961. -/
theorem row_140682 : ordinaryPi (FullData.A.row (140682 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 508961) := ⟨Elkies28.K28Q061.datum258.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140682 : Fin 149155) 508961
    Elkies28.K28Q061.datum258.translatedRoot Elkies28.K28Q061.datum259.translatedRoot Elkies28.K28Q061.datum260.translatedRoot
    Elkies28.K28Q061.datum258.exponent Elkies28.K28Q061.datum259.exponent Elkies28.K28Q061.datum260.exponent
    Elkies28.K28Q061.datum258.root Elkies28.K28Q061.datum259.root Elkies28.K28Q061.datum260.root
    42075 42076 42077
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum258 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum258 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum258 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum259 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum259 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum259 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum260 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum260 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum260 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42077, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140682) =
      [(42075, 2), (42076, 2), (42077, 2)])

/-- Fully split scalar CSR row 140683, above 509053. -/
theorem row_140683 : ordinaryPi (FullData.A.row (140683 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 509053) := ⟨Elkies28.K28Q061.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140683 : Fin 149155) 509053
    Elkies28.K28Q061.datum264.translatedRoot Elkies28.K28Q061.datum265.translatedRoot Elkies28.K28Q061.datum266.translatedRoot
    Elkies28.K28Q061.datum264.exponent Elkies28.K28Q061.datum265.exponent Elkies28.K28Q061.datum266.exponent
    Elkies28.K28Q061.datum264.root Elkies28.K28Q061.datum265.root Elkies28.K28Q061.datum266.root
    42081 42082 42083
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum264 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum264 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum264 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum265 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum265 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum265 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum266 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum266 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum266 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42083, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140683) =
      [(42081, 2), (42082, 2), (42083, 2)])

/-- Fully split scalar CSR row 140684, above 509087. -/
theorem row_140684 : ordinaryPi (FullData.A.row (140684 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 509087) := ⟨Elkies28.K28Q061.datum268.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140684 : Fin 149155) 509087
    Elkies28.K28Q061.datum268.translatedRoot Elkies28.K28Q061.datum269.translatedRoot Elkies28.K28Q061.datum270.translatedRoot
    Elkies28.K28Q061.datum268.exponent Elkies28.K28Q061.datum269.exponent Elkies28.K28Q061.datum270.exponent
    Elkies28.K28Q061.datum268.root Elkies28.K28Q061.datum269.root Elkies28.K28Q061.datum270.root
    42085 42086 42087
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum268 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum268 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum268 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum269 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum269 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum269 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum270 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum270 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum270 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42087, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140684) =
      [(42085, 2), (42086, 2), (42087, 2)])

/-- Fully split scalar CSR row 140685, above 509413. -/
theorem row_140685 : ordinaryPi (FullData.A.row (140685 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 509413) := ⟨Elkies28.K28Q061.datum279.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140685 : Fin 149155) 509413
    Elkies28.K28Q061.datum279.translatedRoot Elkies28.K28Q061.datum280.translatedRoot Elkies28.K28Q061.datum281.translatedRoot
    Elkies28.K28Q061.datum279.exponent Elkies28.K28Q061.datum280.exponent Elkies28.K28Q061.datum281.exponent
    Elkies28.K28Q061.datum279.root Elkies28.K28Q061.datum280.root Elkies28.K28Q061.datum281.root
    42096 42097 42098
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum279 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum279 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum279 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum280 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum280 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum280 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum281 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum281 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum281 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42098, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140685) =
      [(42096, 2), (42097, 2), (42098, 2)])

/-- Fully split scalar CSR row 140686, above 509441. -/
theorem row_140686 : ordinaryPi (FullData.A.row (140686 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 509441) := ⟨Elkies28.K28Q061.datum282.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140686 : Fin 149155) 509441
    Elkies28.K28Q061.datum282.translatedRoot Elkies28.K28Q061.datum283.translatedRoot Elkies28.K28Q061.datum284.translatedRoot
    Elkies28.K28Q061.datum282.exponent Elkies28.K28Q061.datum283.exponent Elkies28.K28Q061.datum284.exponent
    Elkies28.K28Q061.datum282.root Elkies28.K28Q061.datum283.root Elkies28.K28Q061.datum284.root
    42099 42100 42101
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum282 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum282 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum282 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum283 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum283 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum283 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum284 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum284 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum284 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42101, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140686) =
      [(42099, 2), (42100, 2), (42101, 2)])

/-- Fully split scalar CSR row 140687, above 509477. -/
theorem row_140687 : ordinaryPi (FullData.A.row (140687 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 509477) := ⟨Elkies28.K28Q061.datum285.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140687 : Fin 149155) 509477
    Elkies28.K28Q061.datum285.translatedRoot Elkies28.K28Q061.datum286.translatedRoot Elkies28.K28Q061.datum287.translatedRoot
    Elkies28.K28Q061.datum285.exponent Elkies28.K28Q061.datum286.exponent Elkies28.K28Q061.datum287.exponent
    Elkies28.K28Q061.datum285.root Elkies28.K28Q061.datum286.root Elkies28.K28Q061.datum287.root
    42102 42103 42104
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum285 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum285 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum285 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum286 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum286 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum286 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum287 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum287 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum287 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42104, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140687) =
      [(42102, 2), (42103, 2), (42104, 2)])

/-- Fully split scalar CSR row 140688, above 509513. -/
theorem row_140688 : ordinaryPi (FullData.A.row (140688 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 509513) := ⟨Elkies28.K28Q061.datum288.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140688 : Fin 149155) 509513
    Elkies28.K28Q061.datum288.translatedRoot Elkies28.K28Q061.datum289.translatedRoot Elkies28.K28Q061.datum290.translatedRoot
    Elkies28.K28Q061.datum288.exponent Elkies28.K28Q061.datum289.exponent Elkies28.K28Q061.datum290.exponent
    Elkies28.K28Q061.datum288.root Elkies28.K28Q061.datum289.root Elkies28.K28Q061.datum290.root
    42105 42106 42107
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum288 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum288 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum288 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum289 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum289 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum289 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum290 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum290 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum290 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42107, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140688) =
      [(42105, 2), (42106, 2), (42107, 2)])

/-- Fully split scalar CSR row 140689, above 509687. -/
theorem row_140689 : ordinaryPi (FullData.A.row (140689 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 509687) := ⟨Elkies28.K28Q061.datum301.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140689 : Fin 149155) 509687
    Elkies28.K28Q061.datum301.translatedRoot Elkies28.K28Q061.datum302.translatedRoot Elkies28.K28Q061.datum303.translatedRoot
    Elkies28.K28Q061.datum301.exponent Elkies28.K28Q061.datum302.exponent Elkies28.K28Q061.datum303.exponent
    Elkies28.K28Q061.datum301.root Elkies28.K28Q061.datum302.root Elkies28.K28Q061.datum303.root
    42118 42119 42120
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum301 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum301 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum301 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum302 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum302 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum302 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum303 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum303 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum303 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42120, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140689) =
      [(42118, 2), (42119, 2), (42120, 2)])

/-- Fully split scalar CSR row 140690, above 509689. -/
theorem row_140690 : ordinaryPi (FullData.A.row (140690 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 509689) := ⟨Elkies28.K28Q061.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140690 : Fin 149155) 509689
    Elkies28.K28Q061.datum304.translatedRoot Elkies28.K28Q061.datum305.translatedRoot Elkies28.K28Q061.datum306.translatedRoot
    Elkies28.K28Q061.datum304.exponent Elkies28.K28Q061.datum305.exponent Elkies28.K28Q061.datum306.exponent
    Elkies28.K28Q061.datum304.root Elkies28.K28Q061.datum305.root Elkies28.K28Q061.datum306.root
    42121 42122 42123
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum304 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum304 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum304 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum305 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum305 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum305 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum306 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum306 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum306 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42123, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140690) =
      [(42121, 2), (42122, 2), (42123, 2)])

/-- Fully split scalar CSR row 140691, above 509699. -/
theorem row_140691 : ordinaryPi (FullData.A.row (140691 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 509699) := ⟨Elkies28.K28Q061.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140691 : Fin 149155) 509699
    Elkies28.K28Q061.datum307.translatedRoot Elkies28.K28Q061.datum308.translatedRoot Elkies28.K28Q061.datum309.translatedRoot
    Elkies28.K28Q061.datum307.exponent Elkies28.K28Q061.datum308.exponent Elkies28.K28Q061.datum309.exponent
    Elkies28.K28Q061.datum307.root Elkies28.K28Q061.datum308.root Elkies28.K28Q061.datum309.root
    42124 42125 42126
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum307 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum307 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum307 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum308 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum308 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum308 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum309 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum309 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum309 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42126, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140691) =
      [(42124, 2), (42125, 2), (42126, 2)])

/-- Fully split scalar CSR row 140692, above 509909. -/
theorem row_140692 : ordinaryPi (FullData.A.row (140692 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 509909) := ⟨Elkies28.K28Q061.datum320.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140692 : Fin 149155) 509909
    Elkies28.K28Q061.datum320.translatedRoot Elkies28.K28Q061.datum321.translatedRoot Elkies28.K28Q061.datum322.translatedRoot
    Elkies28.K28Q061.datum320.exponent Elkies28.K28Q061.datum321.exponent Elkies28.K28Q061.datum322.exponent
    Elkies28.K28Q061.datum320.root Elkies28.K28Q061.datum321.root Elkies28.K28Q061.datum322.root
    42137 42138 42139
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum320 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum320 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum320 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42137, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum321 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum321 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum321 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum322 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum322 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum322 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42139, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140692) =
      [(42137, 2), (42138, 2), (42139, 2)])

/-- Fully split scalar CSR row 140693, above 510061. -/
theorem row_140693 : ordinaryPi (FullData.A.row (140693 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 510061) := ⟨Elkies28.K28Q061.datum329.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140693 : Fin 149155) 510061
    Elkies28.K28Q061.datum329.translatedRoot Elkies28.K28Q061.datum330.translatedRoot Elkies28.K28Q061.datum331.translatedRoot
    Elkies28.K28Q061.datum329.exponent Elkies28.K28Q061.datum330.exponent Elkies28.K28Q061.datum331.exponent
    Elkies28.K28Q061.datum329.root Elkies28.K28Q061.datum330.root Elkies28.K28Q061.datum331.root
    42146 42147 42148
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum329 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum329 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum329 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum330 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum330 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum330 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum331 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum331 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum331 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42148, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140693) =
      [(42146, 2), (42147, 2), (42148, 2)])

/-- Fully split scalar CSR row 140694, above 510073. -/
theorem row_140694 : ordinaryPi (FullData.A.row (140694 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 510073) := ⟨Elkies28.K28Q061.datum333.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140694 : Fin 149155) 510073
    Elkies28.K28Q061.datum333.translatedRoot Elkies28.K28Q061.datum334.translatedRoot Elkies28.K28Q061.datum335.translatedRoot
    Elkies28.K28Q061.datum333.exponent Elkies28.K28Q061.datum334.exponent Elkies28.K28Q061.datum335.exponent
    Elkies28.K28Q061.datum333.root Elkies28.K28Q061.datum334.root Elkies28.K28Q061.datum335.root
    42150 42151 42152
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum333 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum333 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum333 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum334 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum334 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum334 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum335 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum335 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum335 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42152, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140694) =
      [(42150, 2), (42151, 2), (42152, 2)])

/-- Fully split scalar CSR row 140695, above 510089. -/
theorem row_140695 : ordinaryPi (FullData.A.row (140695 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 510089) := ⟨Elkies28.K28Q061.datum338.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140695 : Fin 149155) 510089
    Elkies28.K28Q061.datum338.translatedRoot Elkies28.K28Q061.datum339.translatedRoot Elkies28.K28Q061.datum340.translatedRoot
    Elkies28.K28Q061.datum338.exponent Elkies28.K28Q061.datum339.exponent Elkies28.K28Q061.datum340.exponent
    Elkies28.K28Q061.datum338.root Elkies28.K28Q061.datum339.root Elkies28.K28Q061.datum340.root
    42155 42156 42157
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum338 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum338 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum338 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42155, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum339 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum339 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum339 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42156, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum340 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum340 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum340 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42157, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140695) =
      [(42155, 2), (42156, 2), (42157, 2)])

/-- Fully split scalar CSR row 140696, above 510199. -/
theorem row_140696 : ordinaryPi (FullData.A.row (140696 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 510199) := ⟨Elkies28.K28Q061.datum344.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140696 : Fin 149155) 510199
    Elkies28.K28Q061.datum344.translatedRoot Elkies28.K28Q061.datum345.translatedRoot Elkies28.K28Q061.datum346.translatedRoot
    Elkies28.K28Q061.datum344.exponent Elkies28.K28Q061.datum345.exponent Elkies28.K28Q061.datum346.exponent
    Elkies28.K28Q061.datum344.root Elkies28.K28Q061.datum345.root Elkies28.K28Q061.datum346.root
    42161 42162 42163
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum344 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum344 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum344 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum345 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum345 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum345 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum346 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum346 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum346 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42163, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140696) =
      [(42161, 2), (42162, 2), (42163, 2)])

/-- Fully split scalar CSR row 140697, above 510241. -/
theorem row_140697 : ordinaryPi (FullData.A.row (140697 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 510241) := ⟨Elkies28.K28Q061.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140697 : Fin 149155) 510241
    Elkies28.K28Q061.datum348.translatedRoot Elkies28.K28Q061.datum349.translatedRoot Elkies28.K28Q061.datum350.translatedRoot
    Elkies28.K28Q061.datum348.exponent Elkies28.K28Q061.datum349.exponent Elkies28.K28Q061.datum350.exponent
    Elkies28.K28Q061.datum348.root Elkies28.K28Q061.datum349.root Elkies28.K28Q061.datum350.root
    42165 42166 42167
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum348 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum348 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum348 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum349 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum349 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum349 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum350 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum350 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum350 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42167, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140697) =
      [(42165, 2), (42166, 2), (42167, 2)])

/-- Fully split scalar CSR row 140698, above 510247. -/
theorem row_140698 : ordinaryPi (FullData.A.row (140698 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 510247) := ⟨Elkies28.K28Q061.datum351.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140698 : Fin 149155) 510247
    Elkies28.K28Q061.datum351.translatedRoot Elkies28.K28Q061.datum352.translatedRoot Elkies28.K28Q061.datum353.translatedRoot
    Elkies28.K28Q061.datum351.exponent Elkies28.K28Q061.datum352.exponent Elkies28.K28Q061.datum353.exponent
    Elkies28.K28Q061.datum351.root Elkies28.K28Q061.datum352.root Elkies28.K28Q061.datum353.root
    42168 42169 42170
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum351 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum351 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum351 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum352 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum352 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum352 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum353 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum353 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum353 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42170, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140698) =
      [(42168, 2), (42169, 2), (42170, 2)])

/-- Fully split scalar CSR row 140699, above 510361. -/
theorem row_140699 : ordinaryPi (FullData.A.row (140699 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 510361) := ⟨Elkies28.K28Q061.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140699 : Fin 149155) 510361
    Elkies28.K28Q061.datum359.translatedRoot Elkies28.K28Q061.datum360.translatedRoot Elkies28.K28Q061.datum361.translatedRoot
    Elkies28.K28Q061.datum359.exponent Elkies28.K28Q061.datum360.exponent Elkies28.K28Q061.datum361.exponent
    Elkies28.K28Q061.datum359.root Elkies28.K28Q061.datum360.root Elkies28.K28Q061.datum361.root
    42176 42177 42178
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum359 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum359 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum359 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum360 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum360 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum360 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum361 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum361 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum361 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42178, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140699) =
      [(42176, 2), (42177, 2), (42178, 2)])

/-- Fully split scalar CSR row 140700, above 510449. -/
theorem row_140700 : ordinaryPi (FullData.A.row (140700 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 510449) := ⟨Elkies28.K28Q061.datum363.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140700 : Fin 149155) 510449
    Elkies28.K28Q061.datum363.translatedRoot Elkies28.K28Q061.datum364.translatedRoot Elkies28.K28Q061.datum365.translatedRoot
    Elkies28.K28Q061.datum363.exponent Elkies28.K28Q061.datum364.exponent Elkies28.K28Q061.datum365.exponent
    Elkies28.K28Q061.datum363.root Elkies28.K28Q061.datum364.root Elkies28.K28Q061.datum365.root
    42180 42181 42182
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum363 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum363 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum363 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42180, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum364 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum364 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum364 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42181, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum365 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum365 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum365 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42182, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140700) =
      [(42180, 2), (42181, 2), (42182, 2)])

/-- Fully split scalar CSR row 140701, above 510451. -/
theorem row_140701 : ordinaryPi (FullData.A.row (140701 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 510451) := ⟨Elkies28.K28Q061.datum366.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140701 : Fin 149155) 510451
    Elkies28.K28Q061.datum366.translatedRoot Elkies28.K28Q061.datum367.translatedRoot Elkies28.K28Q061.datum368.translatedRoot
    Elkies28.K28Q061.datum366.exponent Elkies28.K28Q061.datum367.exponent Elkies28.K28Q061.datum368.exponent
    Elkies28.K28Q061.datum366.root Elkies28.K28Q061.datum367.root Elkies28.K28Q061.datum368.root
    42183 42184 42185
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum366 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum366 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum366 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum367 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum367 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum367 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum368 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum368 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum368 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42185, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140701) =
      [(42183, 2), (42184, 2), (42185, 2)])

/-- Fully split scalar CSR row 140702, above 510457. -/
theorem row_140702 : ordinaryPi (FullData.A.row (140702 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 510457) := ⟨Elkies28.K28Q061.datum369.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140702 : Fin 149155) 510457
    Elkies28.K28Q061.datum369.translatedRoot Elkies28.K28Q061.datum370.translatedRoot Elkies28.K28Q061.datum371.translatedRoot
    Elkies28.K28Q061.datum369.exponent Elkies28.K28Q061.datum370.exponent Elkies28.K28Q061.datum371.exponent
    Elkies28.K28Q061.datum369.root Elkies28.K28Q061.datum370.root Elkies28.K28Q061.datum371.root
    42186 42187 42188
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum369 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum369 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum369 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum370 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum370 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum370 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum371 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum371 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum371 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42188, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140702) =
      [(42186, 2), (42187, 2), (42188, 2)])

/-- Fully split scalar CSR row 140703, above 510553. -/
theorem row_140703 : ordinaryPi (FullData.A.row (140703 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 510553) := ⟨Elkies28.K28Q061.datum374.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140703 : Fin 149155) 510553
    Elkies28.K28Q061.datum374.translatedRoot Elkies28.K28Q061.datum375.translatedRoot Elkies28.K28Q061.datum376.translatedRoot
    Elkies28.K28Q061.datum374.exponent Elkies28.K28Q061.datum375.exponent Elkies28.K28Q061.datum376.exponent
    Elkies28.K28Q061.datum374.root Elkies28.K28Q061.datum375.root Elkies28.K28Q061.datum376.root
    42191 42192 42193
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum374 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum374 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum374 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum375 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum375 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum375 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum376 ∈ Elkies28.K28C210.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum376 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum376 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42193, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140703) =
      [(42191, 2), (42192, 2), (42193, 2)])

/-- Fully split scalar CSR row 140704, above 510817. -/
theorem row_140704 : ordinaryPi (FullData.A.row (140704 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 510817) := ⟨Elkies28.K28Q061.datum388.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140704 : Fin 149155) 510817
    Elkies28.K28Q061.datum388.translatedRoot Elkies28.K28Q061.datum389.translatedRoot Elkies28.K28Q061.datum390.translatedRoot
    Elkies28.K28Q061.datum388.exponent Elkies28.K28Q061.datum389.exponent Elkies28.K28Q061.datum390.exponent
    Elkies28.K28Q061.datum388.root Elkies28.K28Q061.datum389.root Elkies28.K28Q061.datum390.root
    42205 42206 42207
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum388 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum388 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum388 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum389 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum389 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum389 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum390 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum390 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum390 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42207, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140704) =
      [(42205, 2), (42206, 2), (42207, 2)])

/-- Fully split scalar CSR row 140705, above 510827. -/
theorem row_140705 : ordinaryPi (FullData.A.row (140705 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 510827) := ⟨Elkies28.K28Q061.datum392.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140705 : Fin 149155) 510827
    Elkies28.K28Q061.datum392.translatedRoot Elkies28.K28Q061.datum393.translatedRoot Elkies28.K28Q061.datum394.translatedRoot
    Elkies28.K28Q061.datum392.exponent Elkies28.K28Q061.datum393.exponent Elkies28.K28Q061.datum394.exponent
    Elkies28.K28Q061.datum392.root Elkies28.K28Q061.datum393.root Elkies28.K28Q061.datum394.root
    42209 42210 42211
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum392 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum392 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum392 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum393 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum393 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum393 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum394 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum394 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum394 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42211, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140705) =
      [(42209, 2), (42210, 2), (42211, 2)])

/-- Fully split scalar CSR row 140706, above 510847. -/
theorem row_140706 : ordinaryPi (FullData.A.row (140706 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 510847) := ⟨Elkies28.K28Q061.datum395.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140706 : Fin 149155) 510847
    Elkies28.K28Q061.datum395.translatedRoot Elkies28.K28Q061.datum396.translatedRoot Elkies28.K28Q061.datum397.translatedRoot
    Elkies28.K28Q061.datum395.exponent Elkies28.K28Q061.datum396.exponent Elkies28.K28Q061.datum397.exponent
    Elkies28.K28Q061.datum395.root Elkies28.K28Q061.datum396.root Elkies28.K28Q061.datum397.root
    42212 42213 42214
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum395 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum395 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum395 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42212, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum396 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum396 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum396 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum397 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum397 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum397 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42214, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140706) =
      [(42212, 2), (42213, 2), (42214, 2)])

/-- Fully split scalar CSR row 140707, above 510989. -/
theorem row_140707 : ordinaryPi (FullData.A.row (140707 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 510989) := ⟨Elkies28.K28Q062.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140707 : Fin 149155) 510989
    Elkies28.K28Q062.datum003.translatedRoot Elkies28.K28Q062.datum004.translatedRoot Elkies28.K28Q062.datum005.translatedRoot
    Elkies28.K28Q062.datum003.exponent Elkies28.K28Q062.datum004.exponent Elkies28.K28Q062.datum005.exponent
    Elkies28.K28Q062.datum003.root Elkies28.K28Q062.datum004.root Elkies28.K28Q062.datum005.root
    42220 42221 42222
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum003 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum003 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum003 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum004 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum004 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum004 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum005 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum005 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum005 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42222, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140707) =
      [(42220, 2), (42221, 2), (42222, 2)])

/-- Fully split scalar CSR row 140708, above 511033. -/
theorem row_140708 : ordinaryPi (FullData.A.row (140708 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 511033) := ⟨Elkies28.K28Q062.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140708 : Fin 149155) 511033
    Elkies28.K28Q062.datum007.translatedRoot Elkies28.K28Q062.datum008.translatedRoot Elkies28.K28Q062.datum009.translatedRoot
    Elkies28.K28Q062.datum007.exponent Elkies28.K28Q062.datum008.exponent Elkies28.K28Q062.datum009.exponent
    Elkies28.K28Q062.datum007.root Elkies28.K28Q062.datum008.root Elkies28.K28Q062.datum009.root
    42224 42225 42226
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum007 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum007 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum007 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum008 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum008 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum008 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum009 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum009 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum009 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42226, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140708) =
      [(42224, 2), (42225, 2), (42226, 2)])

/-- Fully split scalar CSR row 140709, above 511109. -/
theorem row_140709 : ordinaryPi (FullData.A.row (140709 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 511109) := ⟨Elkies28.K28Q062.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140709 : Fin 149155) 511109
    Elkies28.K28Q062.datum013.translatedRoot Elkies28.K28Q062.datum014.translatedRoot Elkies28.K28Q062.datum015.translatedRoot
    Elkies28.K28Q062.datum013.exponent Elkies28.K28Q062.datum014.exponent Elkies28.K28Q062.datum015.exponent
    Elkies28.K28Q062.datum013.root Elkies28.K28Q062.datum014.root Elkies28.K28Q062.datum015.root
    42230 42231 42232
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum013 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum013 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum013 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum014 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum014 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum014 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum015 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum015 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum015 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42232, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140709) =
      [(42230, 2), (42231, 2), (42232, 2)])

/-- Fully split scalar CSR row 140710, above 511163. -/
theorem row_140710 : ordinaryPi (FullData.A.row (140710 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 511163) := ⟨Elkies28.K28Q062.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140710 : Fin 149155) 511163
    Elkies28.K28Q062.datum019.translatedRoot Elkies28.K28Q062.datum020.translatedRoot Elkies28.K28Q062.datum021.translatedRoot
    Elkies28.K28Q062.datum019.exponent Elkies28.K28Q062.datum020.exponent Elkies28.K28Q062.datum021.exponent
    Elkies28.K28Q062.datum019.root Elkies28.K28Q062.datum020.root Elkies28.K28Q062.datum021.root
    42236 42237 42238
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum019 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum019 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum019 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42236, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum020 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum020 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum020 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum021 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum021 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum021 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42238, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140710) =
      [(42236, 2), (42237, 2), (42238, 2)])

/-- Fully split scalar CSR row 140711, above 511223. -/
theorem row_140711 : ordinaryPi (FullData.A.row (140711 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 511223) := ⟨Elkies28.K28Q062.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140711 : Fin 149155) 511223
    Elkies28.K28Q062.datum026.translatedRoot Elkies28.K28Q062.datum027.translatedRoot Elkies28.K28Q062.datum028.translatedRoot
    Elkies28.K28Q062.datum026.exponent Elkies28.K28Q062.datum027.exponent Elkies28.K28Q062.datum028.exponent
    Elkies28.K28Q062.datum026.root Elkies28.K28Q062.datum027.root Elkies28.K28Q062.datum028.root
    42243 42244 42245
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum026 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum026 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum026 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum027 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum027 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum027 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum028 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum028 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum028 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42245, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140711) =
      [(42243, 2), (42244, 2), (42245, 2)])

/-- Fully split scalar CSR row 140712, above 511289. -/
theorem row_140712 : ordinaryPi (FullData.A.row (140712 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 511289) := ⟨Elkies28.K28Q062.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140712 : Fin 149155) 511289
    Elkies28.K28Q062.datum032.translatedRoot Elkies28.K28Q062.datum033.translatedRoot Elkies28.K28Q062.datum034.translatedRoot
    Elkies28.K28Q062.datum032.exponent Elkies28.K28Q062.datum033.exponent Elkies28.K28Q062.datum034.exponent
    Elkies28.K28Q062.datum032.root Elkies28.K28Q062.datum033.root Elkies28.K28Q062.datum034.root
    42249 42250 42251
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum032 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum032 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum032 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum033 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum033 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum033 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42250, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum034 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum034 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum034 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42251, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140712) =
      [(42249, 2), (42250, 2), (42251, 2)])

/-- Fully split scalar CSR row 140713, above 511327. -/
theorem row_140713 : ordinaryPi (FullData.A.row (140713 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 511327) := ⟨Elkies28.K28Q062.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140713 : Fin 149155) 511327
    Elkies28.K28Q062.datum036.translatedRoot Elkies28.K28Q062.datum037.translatedRoot Elkies28.K28Q062.datum038.translatedRoot
    Elkies28.K28Q062.datum036.exponent Elkies28.K28Q062.datum037.exponent Elkies28.K28Q062.datum038.exponent
    Elkies28.K28Q062.datum036.root Elkies28.K28Q062.datum037.root Elkies28.K28Q062.datum038.root
    42253 42254 42255
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum036 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum036 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum036 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum037 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum037 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum037 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum038 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum038 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum038 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42255, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140713) =
      [(42253, 2), (42254, 2), (42255, 2)])

/-- Fully split scalar CSR row 140714, above 511391. -/
theorem row_140714 : ordinaryPi (FullData.A.row (140714 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 511391) := ⟨Elkies28.K28Q062.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140714 : Fin 149155) 511391
    Elkies28.K28Q062.datum041.translatedRoot Elkies28.K28Q062.datum042.translatedRoot Elkies28.K28Q062.datum043.translatedRoot
    Elkies28.K28Q062.datum041.exponent Elkies28.K28Q062.datum042.exponent Elkies28.K28Q062.datum043.exponent
    Elkies28.K28Q062.datum041.root Elkies28.K28Q062.datum042.root Elkies28.K28Q062.datum043.root
    42258 42259 42260
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum041 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum041 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum041 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum042 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum042 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum042 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum043 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum043 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum043 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42260, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140714) =
      [(42258, 2), (42259, 2), (42260, 2)])

/-- Fully split scalar CSR row 140715, above 511453. -/
theorem row_140715 : ordinaryPi (FullData.A.row (140715 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 511453) := ⟨Elkies28.K28Q062.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140715 : Fin 149155) 511453
    Elkies28.K28Q062.datum046.translatedRoot Elkies28.K28Q062.datum047.translatedRoot Elkies28.K28Q062.datum048.translatedRoot
    Elkies28.K28Q062.datum046.exponent Elkies28.K28Q062.datum047.exponent Elkies28.K28Q062.datum048.exponent
    Elkies28.K28Q062.datum046.root Elkies28.K28Q062.datum047.root Elkies28.K28Q062.datum048.root
    42263 42264 42265
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum046 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum046 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum046 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum047 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum047 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum047 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum048 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum048 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum048 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42265, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140715) =
      [(42263, 2), (42264, 2), (42265, 2)])

/-- Fully split scalar CSR row 140716, above 511457. -/
theorem row_140716 : ordinaryPi (FullData.A.row (140716 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 511457) := ⟨Elkies28.K28Q062.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140716 : Fin 149155) 511457
    Elkies28.K28Q062.datum049.translatedRoot Elkies28.K28Q062.datum050.translatedRoot Elkies28.K28Q062.datum051.translatedRoot
    Elkies28.K28Q062.datum049.exponent Elkies28.K28Q062.datum050.exponent Elkies28.K28Q062.datum051.exponent
    Elkies28.K28Q062.datum049.root Elkies28.K28Q062.datum050.root Elkies28.K28Q062.datum051.root
    42266 42267 42268
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum049 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum049 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum049 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum050 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum050 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum050 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum051 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum051 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum051 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42268, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140716) =
      [(42266, 2), (42267, 2), (42268, 2)])

/-- Fully split scalar CSR row 140717, above 511487. -/
theorem row_140717 : ordinaryPi (FullData.A.row (140717 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 511487) := ⟨Elkies28.K28Q062.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140717 : Fin 149155) 511487
    Elkies28.K28Q062.datum054.translatedRoot Elkies28.K28Q062.datum055.translatedRoot Elkies28.K28Q062.datum056.translatedRoot
    Elkies28.K28Q062.datum054.exponent Elkies28.K28Q062.datum055.exponent Elkies28.K28Q062.datum056.exponent
    Elkies28.K28Q062.datum054.root Elkies28.K28Q062.datum055.root Elkies28.K28Q062.datum056.root
    42271 42272 42273
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum054 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum054 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum054 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum055 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum055 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum055 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum056 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum056 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum056 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42273, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140717) =
      [(42271, 2), (42272, 2), (42273, 2)])

/-- Fully split scalar CSR row 140718, above 511541. -/
theorem row_140718 : ordinaryPi (FullData.A.row (140718 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 511541) := ⟨Elkies28.K28Q062.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140718 : Fin 149155) 511541
    Elkies28.K28Q062.datum058.translatedRoot Elkies28.K28Q062.datum059.translatedRoot Elkies28.K28Q062.datum060.translatedRoot
    Elkies28.K28Q062.datum058.exponent Elkies28.K28Q062.datum059.exponent Elkies28.K28Q062.datum060.exponent
    Elkies28.K28Q062.datum058.root Elkies28.K28Q062.datum059.root Elkies28.K28Q062.datum060.root
    42275 42276 42277
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum058 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum058 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum058 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum059 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum059 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum059 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum060 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum060 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum060 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42277, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140718) =
      [(42275, 2), (42276, 2), (42277, 2)])

/-- Fully split scalar CSR row 140719, above 511573. -/
theorem row_140719 : ordinaryPi (FullData.A.row (140719 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 511573) := ⟨Elkies28.K28Q062.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140719 : Fin 149155) 511573
    Elkies28.K28Q062.datum063.translatedRoot Elkies28.K28Q062.datum064.translatedRoot Elkies28.K28Q062.datum065.translatedRoot
    Elkies28.K28Q062.datum063.exponent Elkies28.K28Q062.datum064.exponent Elkies28.K28Q062.datum065.exponent
    Elkies28.K28Q062.datum063.root Elkies28.K28Q062.datum064.root Elkies28.K28Q062.datum065.root
    42280 42281 42282
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum063 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum063 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum063 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42280, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum064 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum064 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum064 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum065 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum065 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum065 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42282, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140719) =
      [(42280, 2), (42281, 2), (42282, 2)])

/-- Fully split scalar CSR row 140720, above 511579. -/
theorem row_140720 : ordinaryPi (FullData.A.row (140720 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 511579) := ⟨Elkies28.K28Q062.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140720 : Fin 149155) 511579
    Elkies28.K28Q062.datum066.translatedRoot Elkies28.K28Q062.datum067.translatedRoot Elkies28.K28Q062.datum068.translatedRoot
    Elkies28.K28Q062.datum066.exponent Elkies28.K28Q062.datum067.exponent Elkies28.K28Q062.datum068.exponent
    Elkies28.K28Q062.datum066.root Elkies28.K28Q062.datum067.root Elkies28.K28Q062.datum068.root
    42283 42284 42285
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum066 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum066 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum066 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum067 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum067 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum067 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum068 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum068 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum068 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42285, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140720) =
      [(42283, 2), (42284, 2), (42285, 2)])

/-- Fully split scalar CSR row 140721, above 511627. -/
theorem row_140721 : ordinaryPi (FullData.A.row (140721 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 511627) := ⟨Elkies28.K28Q062.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140721 : Fin 149155) 511627
    Elkies28.K28Q062.datum072.translatedRoot Elkies28.K28Q062.datum073.translatedRoot Elkies28.K28Q062.datum074.translatedRoot
    Elkies28.K28Q062.datum072.exponent Elkies28.K28Q062.datum073.exponent Elkies28.K28Q062.datum074.exponent
    Elkies28.K28Q062.datum072.root Elkies28.K28Q062.datum073.root Elkies28.K28Q062.datum074.root
    42289 42290 42291
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum072 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum072 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum072 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum073 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum073 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum073 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum074 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum074 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum074 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42291, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140721) =
      [(42289, 2), (42290, 2), (42291, 2)])

/-- Fully split scalar CSR row 140722, above 511633. -/
theorem row_140722 : ordinaryPi (FullData.A.row (140722 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 511633) := ⟨Elkies28.K28Q062.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140722 : Fin 149155) 511633
    Elkies28.K28Q062.datum075.translatedRoot Elkies28.K28Q062.datum076.translatedRoot Elkies28.K28Q062.datum077.translatedRoot
    Elkies28.K28Q062.datum075.exponent Elkies28.K28Q062.datum076.exponent Elkies28.K28Q062.datum077.exponent
    Elkies28.K28Q062.datum075.root Elkies28.K28Q062.datum076.root Elkies28.K28Q062.datum077.root
    42292 42293 42294
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum075 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum075 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum075 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum076 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum076 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum076 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum077 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum077 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum077 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42294, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140722) =
      [(42292, 2), (42293, 2), (42294, 2)])

/-- Fully split scalar CSR row 140723, above 511691. -/
theorem row_140723 : ordinaryPi (FullData.A.row (140723 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 511691) := ⟨Elkies28.K28Q062.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140723 : Fin 149155) 511691
    Elkies28.K28Q062.datum078.translatedRoot Elkies28.K28Q062.datum079.translatedRoot Elkies28.K28Q062.datum080.translatedRoot
    Elkies28.K28Q062.datum078.exponent Elkies28.K28Q062.datum079.exponent Elkies28.K28Q062.datum080.exponent
    Elkies28.K28Q062.datum078.root Elkies28.K28Q062.datum079.root Elkies28.K28Q062.datum080.root
    42295 42296 42297
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum078 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum078 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum078 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42295, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum079 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum079 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum079 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum080 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum080 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum080 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42297, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140723) =
      [(42295, 2), (42296, 2), (42297, 2)])

/-- Fully split scalar CSR row 140724, above 511873. -/
theorem row_140724 : ordinaryPi (FullData.A.row (140724 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 511873) := ⟨Elkies28.K28Q062.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140724 : Fin 149155) 511873
    Elkies28.K28Q062.datum088.translatedRoot Elkies28.K28Q062.datum089.translatedRoot Elkies28.K28Q062.datum090.translatedRoot
    Elkies28.K28Q062.datum088.exponent Elkies28.K28Q062.datum089.exponent Elkies28.K28Q062.datum090.exponent
    Elkies28.K28Q062.datum088.root Elkies28.K28Q062.datum089.root Elkies28.K28Q062.datum090.root
    42305 42306 42307
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum088 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum088 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum088 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum089 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum089 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum089 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum090 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum090 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum090 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42307, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140724) =
      [(42305, 2), (42306, 2), (42307, 2)])

/-- Fully split scalar CSR row 140725, above 512021. -/
theorem row_140725 : ordinaryPi (FullData.A.row (140725 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 512021) := ⟨Elkies28.K28Q062.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140725 : Fin 149155) 512021
    Elkies28.K28Q062.datum101.translatedRoot Elkies28.K28Q062.datum102.translatedRoot Elkies28.K28Q062.datum103.translatedRoot
    Elkies28.K28Q062.datum101.exponent Elkies28.K28Q062.datum102.exponent Elkies28.K28Q062.datum103.exponent
    Elkies28.K28Q062.datum101.root Elkies28.K28Q062.datum102.root Elkies28.K28Q062.datum103.root
    42318 42319 42320
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum101 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum101 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum101 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum102 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum102 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum102 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum103 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum103 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum103 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42320, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140725) =
      [(42318, 2), (42319, 2), (42320, 2)])

/-- Fully split scalar CSR row 140726, above 512093. -/
theorem row_140726 : ordinaryPi (FullData.A.row (140726 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 512093) := ⟨Elkies28.K28Q062.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140726 : Fin 149155) 512093
    Elkies28.K28Q062.datum105.translatedRoot Elkies28.K28Q062.datum106.translatedRoot Elkies28.K28Q062.datum107.translatedRoot
    Elkies28.K28Q062.datum105.exponent Elkies28.K28Q062.datum106.exponent Elkies28.K28Q062.datum107.exponent
    Elkies28.K28Q062.datum105.root Elkies28.K28Q062.datum106.root Elkies28.K28Q062.datum107.root
    42322 42323 42324
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum105 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum105 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum105 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum106 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum106 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum106 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42323, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum107 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum107 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum107 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42324, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140726) =
      [(42322, 2), (42323, 2), (42324, 2)])

/-- Fully split scalar CSR row 140727, above 512353. -/
theorem row_140727 : ordinaryPi (FullData.A.row (140727 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 512353) := ⟨Elkies28.K28Q062.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140727 : Fin 149155) 512353
    Elkies28.K28Q062.datum115.translatedRoot Elkies28.K28Q062.datum116.translatedRoot Elkies28.K28Q062.datum117.translatedRoot
    Elkies28.K28Q062.datum115.exponent Elkies28.K28Q062.datum116.exponent Elkies28.K28Q062.datum117.exponent
    Elkies28.K28Q062.datum115.root Elkies28.K28Q062.datum116.root Elkies28.K28Q062.datum117.root
    42332 42333 42334
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum115 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum115 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum115 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum116 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum116 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum116 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum117 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum117 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum117 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42334, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140727) =
      [(42332, 2), (42333, 2), (42334, 2)])

/-- Fully split scalar CSR row 140728, above 512429. -/
theorem row_140728 : ordinaryPi (FullData.A.row (140728 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 512429) := ⟨Elkies28.K28Q062.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140728 : Fin 149155) 512429
    Elkies28.K28Q062.datum120.translatedRoot Elkies28.K28Q062.datum121.translatedRoot Elkies28.K28Q062.datum122.translatedRoot
    Elkies28.K28Q062.datum120.exponent Elkies28.K28Q062.datum121.exponent Elkies28.K28Q062.datum122.exponent
    Elkies28.K28Q062.datum120.root Elkies28.K28Q062.datum121.root Elkies28.K28Q062.datum122.root
    42337 42338 42339
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum120 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum120 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum120 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42337, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum121 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum121 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum121 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum122 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum122 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum122 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42339, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140728) =
      [(42337, 2), (42338, 2), (42339, 2)])

/-- Fully split scalar CSR row 140729, above 512543. -/
theorem row_140729 : ordinaryPi (FullData.A.row (140729 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 512543) := ⟨Elkies28.K28Q062.datum128.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140729 : Fin 149155) 512543
    Elkies28.K28Q062.datum128.translatedRoot Elkies28.K28Q062.datum129.translatedRoot Elkies28.K28Q062.datum130.translatedRoot
    Elkies28.K28Q062.datum128.exponent Elkies28.K28Q062.datum129.exponent Elkies28.K28Q062.datum130.exponent
    Elkies28.K28Q062.datum128.root Elkies28.K28Q062.datum129.root Elkies28.K28Q062.datum130.root
    42345 42346 42347
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum128 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum128 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum128 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum129 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum129 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum129 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum130 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum130 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum130 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42347, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140729) =
      [(42345, 2), (42346, 2), (42347, 2)])

/-- Fully split scalar CSR row 140730, above 512593. -/
theorem row_140730 : ordinaryPi (FullData.A.row (140730 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 512593) := ⟨Elkies28.K28Q062.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140730 : Fin 149155) 512593
    Elkies28.K28Q062.datum134.translatedRoot Elkies28.K28Q062.datum135.translatedRoot Elkies28.K28Q062.datum136.translatedRoot
    Elkies28.K28Q062.datum134.exponent Elkies28.K28Q062.datum135.exponent Elkies28.K28Q062.datum136.exponent
    Elkies28.K28Q062.datum134.root Elkies28.K28Q062.datum135.root Elkies28.K28Q062.datum136.root
    42351 42352 42353
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum134 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum134 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum134 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum135 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum135 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum135 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum136 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum136 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum136 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42353, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140730) =
      [(42351, 2), (42352, 2), (42353, 2)])

/-- Fully split scalar CSR row 140731, above 512767. -/
theorem row_140731 : ordinaryPi (FullData.A.row (140731 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 512767) := ⟨Elkies28.K28Q062.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140731 : Fin 149155) 512767
    Elkies28.K28Q062.datum147.translatedRoot Elkies28.K28Q062.datum148.translatedRoot Elkies28.K28Q062.datum149.translatedRoot
    Elkies28.K28Q062.datum147.exponent Elkies28.K28Q062.datum148.exponent Elkies28.K28Q062.datum149.exponent
    Elkies28.K28Q062.datum147.root Elkies28.K28Q062.datum148.root Elkies28.K28Q062.datum149.root
    42364 42365 42366
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum147 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum147 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum147 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum148 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum148 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum148 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum149 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum149 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum149 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42366, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140731) =
      [(42364, 2), (42365, 2), (42366, 2)])

/-- Fully split scalar CSR row 140732, above 512917. -/
theorem row_140732 : ordinaryPi (FullData.A.row (140732 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 512917) := ⟨Elkies28.K28Q062.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140732 : Fin 149155) 512917
    Elkies28.K28Q062.datum156.translatedRoot Elkies28.K28Q062.datum157.translatedRoot Elkies28.K28Q062.datum158.translatedRoot
    Elkies28.K28Q062.datum156.exponent Elkies28.K28Q062.datum157.exponent Elkies28.K28Q062.datum158.exponent
    Elkies28.K28Q062.datum156.root Elkies28.K28Q062.datum157.root Elkies28.K28Q062.datum158.root
    42373 42374 42375
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum156 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum156 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum156 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum157 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum157 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum157 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum158 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum158 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum158 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42375, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140732) =
      [(42373, 2), (42374, 2), (42375, 2)])

/-- Fully split scalar CSR row 140733, above 512977. -/
theorem row_140733 : ordinaryPi (FullData.A.row (140733 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 512977) := ⟨Elkies28.K28Q062.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140733 : Fin 149155) 512977
    Elkies28.K28Q062.datum161.translatedRoot Elkies28.K28Q062.datum162.translatedRoot Elkies28.K28Q062.datum163.translatedRoot
    Elkies28.K28Q062.datum161.exponent Elkies28.K28Q062.datum162.exponent Elkies28.K28Q062.datum163.exponent
    Elkies28.K28Q062.datum161.root Elkies28.K28Q062.datum162.root Elkies28.K28Q062.datum163.root
    42378 42379 42380
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum161 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum161 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum161 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum162 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum162 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum162 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum163 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum163 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum163 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42380, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140733) =
      [(42378, 2), (42379, 2), (42380, 2)])

/-- Fully split scalar CSR row 140734, above 513109. -/
theorem row_140734 : ordinaryPi (FullData.A.row (140734 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 513109) := ⟨Elkies28.K28Q062.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140734 : Fin 149155) 513109
    Elkies28.K28Q062.datum174.translatedRoot Elkies28.K28Q062.datum175.translatedRoot Elkies28.K28Q062.datum176.translatedRoot
    Elkies28.K28Q062.datum174.exponent Elkies28.K28Q062.datum175.exponent Elkies28.K28Q062.datum176.exponent
    Elkies28.K28Q062.datum174.root Elkies28.K28Q062.datum175.root Elkies28.K28Q062.datum176.root
    42391 42392 42393
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum174 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum174 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum174 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum175 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum175 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum175 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum176 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum176 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum176 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42393, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140734) =
      [(42391, 2), (42392, 2), (42393, 2)])

/-- Fully split scalar CSR row 140735, above 513137. -/
theorem row_140735 : ordinaryPi (FullData.A.row (140735 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 513137) := ⟨Elkies28.K28Q062.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140735 : Fin 149155) 513137
    Elkies28.K28Q062.datum177.translatedRoot Elkies28.K28Q062.datum178.translatedRoot Elkies28.K28Q062.datum179.translatedRoot
    Elkies28.K28Q062.datum177.exponent Elkies28.K28Q062.datum178.exponent Elkies28.K28Q062.datum179.exponent
    Elkies28.K28Q062.datum177.root Elkies28.K28Q062.datum178.root Elkies28.K28Q062.datum179.root
    42394 42395 42396
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum177 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum177 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum177 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum178 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum178 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum178 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum179 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum179 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum179 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42396, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140735) =
      [(42394, 2), (42395, 2), (42396, 2)])

/-- Fully split scalar CSR row 140736, above 513167. -/
theorem row_140736 : ordinaryPi (FullData.A.row (140736 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 513167) := ⟨Elkies28.K28Q062.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140736 : Fin 149155) 513167
    Elkies28.K28Q062.datum181.translatedRoot Elkies28.K28Q062.datum182.translatedRoot Elkies28.K28Q062.datum183.translatedRoot
    Elkies28.K28Q062.datum181.exponent Elkies28.K28Q062.datum182.exponent Elkies28.K28Q062.datum183.exponent
    Elkies28.K28Q062.datum181.root Elkies28.K28Q062.datum182.root Elkies28.K28Q062.datum183.root
    42398 42399 42400
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum181 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum181 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum181 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum182 ∈ Elkies28.K28C211.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum182 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum182 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum183 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum183 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum183 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42400, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140736) =
      [(42398, 2), (42399, 2), (42400, 2)])

/-- Fully split scalar CSR row 140737, above 513473. -/
theorem row_140737 : ordinaryPi (FullData.A.row (140737 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 513473) := ⟨Elkies28.K28Q062.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140737 : Fin 149155) 513473
    Elkies28.K28Q062.datum196.translatedRoot Elkies28.K28Q062.datum197.translatedRoot Elkies28.K28Q062.datum198.translatedRoot
    Elkies28.K28Q062.datum196.exponent Elkies28.K28Q062.datum197.exponent Elkies28.K28Q062.datum198.exponent
    Elkies28.K28Q062.datum196.root Elkies28.K28Q062.datum197.root Elkies28.K28Q062.datum198.root
    42413 42414 42415
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum196 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum196 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum196 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42413, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum197 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum197 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum197 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum198 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum198 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum198 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42415, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140737) =
      [(42413, 2), (42414, 2), (42415, 2)])

/-- Fully split scalar CSR row 140738, above 513649. -/
theorem row_140738 : ordinaryPi (FullData.A.row (140738 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 513649) := ⟨Elkies28.K28Q062.datum203.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140738 : Fin 149155) 513649
    Elkies28.K28Q062.datum203.translatedRoot Elkies28.K28Q062.datum204.translatedRoot Elkies28.K28Q062.datum205.translatedRoot
    Elkies28.K28Q062.datum203.exponent Elkies28.K28Q062.datum204.exponent Elkies28.K28Q062.datum205.exponent
    Elkies28.K28Q062.datum203.root Elkies28.K28Q062.datum204.root Elkies28.K28Q062.datum205.root
    42420 42421 42422
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum203 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum203 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum203 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum204 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum204 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum204 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum205 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum205 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum205 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42422, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140738) =
      [(42420, 2), (42421, 2), (42422, 2)])

/-- Fully split scalar CSR row 140739, above 513673. -/
theorem row_140739 : ordinaryPi (FullData.A.row (140739 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 513673) := ⟨Elkies28.K28Q062.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140739 : Fin 149155) 513673
    Elkies28.K28Q062.datum206.translatedRoot Elkies28.K28Q062.datum207.translatedRoot Elkies28.K28Q062.datum208.translatedRoot
    Elkies28.K28Q062.datum206.exponent Elkies28.K28Q062.datum207.exponent Elkies28.K28Q062.datum208.exponent
    Elkies28.K28Q062.datum206.root Elkies28.K28Q062.datum207.root Elkies28.K28Q062.datum208.root
    42423 42424 42425
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum206 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum206 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum206 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum207 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum207 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum207 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum208 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum208 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum208 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42425, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140739) =
      [(42423, 2), (42424, 2), (42425, 2)])

/-- Fully split scalar CSR row 140740, above 513767. -/
theorem row_140740 : ordinaryPi (FullData.A.row (140740 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 513767) := ⟨Elkies28.K28Q062.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140740 : Fin 149155) 513767
    Elkies28.K28Q062.datum213.translatedRoot Elkies28.K28Q062.datum214.translatedRoot Elkies28.K28Q062.datum215.translatedRoot
    Elkies28.K28Q062.datum213.exponent Elkies28.K28Q062.datum214.exponent Elkies28.K28Q062.datum215.exponent
    Elkies28.K28Q062.datum213.root Elkies28.K28Q062.datum214.root Elkies28.K28Q062.datum215.root
    42430 42431 42432
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum213 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum213 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum213 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum214 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum214 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum214 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum215 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum215 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum215 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42432, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140740) =
      [(42430, 2), (42431, 2), (42432, 2)])

/-- Fully split scalar CSR row 140741, above 513781. -/
theorem row_140741 : ordinaryPi (FullData.A.row (140741 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 513781) := ⟨Elkies28.K28Q062.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140741 : Fin 149155) 513781
    Elkies28.K28Q062.datum217.translatedRoot Elkies28.K28Q062.datum218.translatedRoot Elkies28.K28Q062.datum219.translatedRoot
    Elkies28.K28Q062.datum217.exponent Elkies28.K28Q062.datum218.exponent Elkies28.K28Q062.datum219.exponent
    Elkies28.K28Q062.datum217.root Elkies28.K28Q062.datum218.root Elkies28.K28Q062.datum219.root
    42434 42435 42436
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum217 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum217 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum217 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42434, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum218 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum218 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum218 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum219 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum219 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum219 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42436, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140741) =
      [(42434, 2), (42435, 2), (42436, 2)])

/-- Fully split scalar CSR row 140742, above 513839. -/
theorem row_140742 : ordinaryPi (FullData.A.row (140742 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 513839) := ⟨Elkies28.K28Q062.datum220.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140742 : Fin 149155) 513839
    Elkies28.K28Q062.datum220.translatedRoot Elkies28.K28Q062.datum221.translatedRoot Elkies28.K28Q062.datum222.translatedRoot
    Elkies28.K28Q062.datum220.exponent Elkies28.K28Q062.datum221.exponent Elkies28.K28Q062.datum222.exponent
    Elkies28.K28Q062.datum220.root Elkies28.K28Q062.datum221.root Elkies28.K28Q062.datum222.root
    42437 42438 42439
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum220 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum220 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum220 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum221 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum221 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum221 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42438, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum222 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum222 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum222 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42439, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140742) =
      [(42437, 2), (42438, 2), (42439, 2)])

/-- Fully split scalar CSR row 140743, above 514081. -/
theorem row_140743 : ordinaryPi (FullData.A.row (140743 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 514081) := ⟨Elkies28.K28Q062.datum237.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140743 : Fin 149155) 514081
    Elkies28.K28Q062.datum237.translatedRoot Elkies28.K28Q062.datum238.translatedRoot Elkies28.K28Q062.datum239.translatedRoot
    Elkies28.K28Q062.datum237.exponent Elkies28.K28Q062.datum238.exponent Elkies28.K28Q062.datum239.exponent
    Elkies28.K28Q062.datum237.root Elkies28.K28Q062.datum238.root Elkies28.K28Q062.datum239.root
    42454 42455 42456
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum237 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum237 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum237 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum238 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum238 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum238 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum239 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum239 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum239 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42456, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140743) =
      [(42454, 2), (42455, 2), (42456, 2)])

/-- Fully split scalar CSR row 140744, above 514127. -/
theorem row_140744 : ordinaryPi (FullData.A.row (140744 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 514127) := ⟨Elkies28.K28Q062.datum242.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140744 : Fin 149155) 514127
    Elkies28.K28Q062.datum242.translatedRoot Elkies28.K28Q062.datum243.translatedRoot Elkies28.K28Q062.datum244.translatedRoot
    Elkies28.K28Q062.datum242.exponent Elkies28.K28Q062.datum243.exponent Elkies28.K28Q062.datum244.exponent
    Elkies28.K28Q062.datum242.root Elkies28.K28Q062.datum243.root Elkies28.K28Q062.datum244.root
    42459 42460 42461
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum242 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum242 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum242 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum243 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum243 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum243 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum244 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum244 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum244 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42461, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140744) =
      [(42459, 2), (42460, 2), (42461, 2)])

/-- Fully split scalar CSR row 140745, above 514147. -/
theorem row_140745 : ordinaryPi (FullData.A.row (140745 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 514147) := ⟨Elkies28.K28Q062.datum245.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140745 : Fin 149155) 514147
    Elkies28.K28Q062.datum245.translatedRoot Elkies28.K28Q062.datum246.translatedRoot Elkies28.K28Q062.datum247.translatedRoot
    Elkies28.K28Q062.datum245.exponent Elkies28.K28Q062.datum246.exponent Elkies28.K28Q062.datum247.exponent
    Elkies28.K28Q062.datum245.root Elkies28.K28Q062.datum246.root Elkies28.K28Q062.datum247.root
    42462 42463 42464
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum245 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum245 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum245 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum246 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum246 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum246 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum247 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum247 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum247 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42464, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140745) =
      [(42462, 2), (42463, 2), (42464, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
