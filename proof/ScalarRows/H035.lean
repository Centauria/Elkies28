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
/-- Fully split scalar CSR row 137146, above 235891. -/
theorem row_137146 : ordinaryPi (FullData.A.row (137146 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 235891) := ⟨Elkies28.K28Q008.datum297.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137146 : Fin 149155) 235891
    Elkies28.K28Q008.datum297.translatedRoot Elkies28.K28Q008.datum298.translatedRoot Elkies28.K28Q008.datum299.translatedRoot
    Elkies28.K28Q008.datum297.exponent Elkies28.K28Q008.datum298.exponent Elkies28.K28Q008.datum299.exponent
    Elkies28.K28Q008.datum297.root Elkies28.K28Q008.datum298.root Elkies28.K28Q008.datum299.root
    20914 20915 20916
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum297 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum297 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum297 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20914, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum298 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum298 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum298 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum299 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum299 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum299 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20916, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137146) =
      [(20914, 2), (20915, 2), (20916, 2)])

/-- Fully split scalar CSR row 137147, above 235967. -/
theorem row_137147 : ordinaryPi (FullData.A.row (137147 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 235967) := ⟨Elkies28.K28Q008.datum301.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137147 : Fin 149155) 235967
    Elkies28.K28Q008.datum301.translatedRoot Elkies28.K28Q008.datum302.translatedRoot Elkies28.K28Q008.datum303.translatedRoot
    Elkies28.K28Q008.datum301.exponent Elkies28.K28Q008.datum302.exponent Elkies28.K28Q008.datum303.exponent
    Elkies28.K28Q008.datum301.root Elkies28.K28Q008.datum302.root Elkies28.K28Q008.datum303.root
    20918 20919 20920
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum301 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum301 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum301 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum302 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum302 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum302 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20919, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum303 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum303 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum303 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20920, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137147) =
      [(20918, 2), (20919, 2), (20920, 2)])

/-- Fully split scalar CSR row 137148, above 236293. -/
theorem row_137148 : ordinaryPi (FullData.A.row (137148 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 236293) := ⟨Elkies28.K28Q008.datum316.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137148 : Fin 149155) 236293
    Elkies28.K28Q008.datum316.translatedRoot Elkies28.K28Q008.datum317.translatedRoot Elkies28.K28Q008.datum318.translatedRoot
    Elkies28.K28Q008.datum316.exponent Elkies28.K28Q008.datum317.exponent Elkies28.K28Q008.datum318.exponent
    Elkies28.K28Q008.datum316.root Elkies28.K28Q008.datum317.root Elkies28.K28Q008.datum318.root
    20933 20934 20935
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum316 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum316 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum316 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum317 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum317 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum317 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum318 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum318 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum318 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20935, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137148) =
      [(20933, 2), (20934, 2), (20935, 2)])

/-- Fully split scalar CSR row 137149, above 236377. -/
theorem row_137149 : ordinaryPi (FullData.A.row (137149 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 236377) := ⟨Elkies28.K28Q008.datum320.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137149 : Fin 149155) 236377
    Elkies28.K28Q008.datum320.translatedRoot Elkies28.K28Q008.datum321.translatedRoot Elkies28.K28Q008.datum322.translatedRoot
    Elkies28.K28Q008.datum320.exponent Elkies28.K28Q008.datum321.exponent Elkies28.K28Q008.datum322.exponent
    Elkies28.K28Q008.datum320.root Elkies28.K28Q008.datum321.root Elkies28.K28Q008.datum322.root
    20937 20938 20939
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum320 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum320 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum320 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum321 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum321 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum321 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20938, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum322 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum322 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum322 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20939, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137149) =
      [(20937, 2), (20938, 2), (20939, 2)])

/-- Fully split scalar CSR row 137150, above 236519. -/
theorem row_137150 : ordinaryPi (FullData.A.row (137150 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 236519) := ⟨Elkies28.K28Q008.datum329.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137150 : Fin 149155) 236519
    Elkies28.K28Q008.datum329.translatedRoot Elkies28.K28Q008.datum330.translatedRoot Elkies28.K28Q008.datum331.translatedRoot
    Elkies28.K28Q008.datum329.exponent Elkies28.K28Q008.datum330.exponent Elkies28.K28Q008.datum331.exponent
    Elkies28.K28Q008.datum329.root Elkies28.K28Q008.datum330.root Elkies28.K28Q008.datum331.root
    20946 20947 20948
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum329 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum329 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum329 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum330 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum330 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum330 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum331 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum331 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum331 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20948, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137150) =
      [(20946, 2), (20947, 2), (20948, 2)])

/-- Fully split scalar CSR row 137151, above 236641. -/
theorem row_137151 : ordinaryPi (FullData.A.row (137151 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 236641) := ⟨Elkies28.K28Q008.datum335.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137151 : Fin 149155) 236641
    Elkies28.K28Q008.datum335.translatedRoot Elkies28.K28Q008.datum336.translatedRoot Elkies28.K28Q008.datum337.translatedRoot
    Elkies28.K28Q008.datum335.exponent Elkies28.K28Q008.datum336.exponent Elkies28.K28Q008.datum337.exponent
    Elkies28.K28Q008.datum335.root Elkies28.K28Q008.datum336.root Elkies28.K28Q008.datum337.root
    20952 20953 20954
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum335 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum335 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum335 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum336 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum336 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum336 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum337 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum337 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum337 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20954, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137151) =
      [(20952, 2), (20953, 2), (20954, 2)])

/-- Fully split scalar CSR row 137152, above 236659. -/
theorem row_137152 : ordinaryPi (FullData.A.row (137152 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 236659) := ⟨Elkies28.K28Q008.datum339.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137152 : Fin 149155) 236659
    Elkies28.K28Q008.datum339.translatedRoot Elkies28.K28Q008.datum340.translatedRoot Elkies28.K28Q008.datum341.translatedRoot
    Elkies28.K28Q008.datum339.exponent Elkies28.K28Q008.datum340.exponent Elkies28.K28Q008.datum341.exponent
    Elkies28.K28Q008.datum339.root Elkies28.K28Q008.datum340.root Elkies28.K28Q008.datum341.root
    20956 20957 20958
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum339 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum339 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum339 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum340 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum340 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum340 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum341 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum341 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum341 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20958, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137152) =
      [(20956, 2), (20957, 2), (20958, 2)])

/-- Fully split scalar CSR row 137153, above 236699. -/
theorem row_137153 : ordinaryPi (FullData.A.row (137153 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 236699) := ⟨Elkies28.K28Q008.datum342.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137153 : Fin 149155) 236699
    Elkies28.K28Q008.datum342.translatedRoot Elkies28.K28Q008.datum343.translatedRoot Elkies28.K28Q008.datum344.translatedRoot
    Elkies28.K28Q008.datum342.exponent Elkies28.K28Q008.datum343.exponent Elkies28.K28Q008.datum344.exponent
    Elkies28.K28Q008.datum342.root Elkies28.K28Q008.datum343.root Elkies28.K28Q008.datum344.root
    20959 20960 20961
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum342 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum342 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum342 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum343 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum343 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum343 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum344 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum344 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum344 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20961, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137153) =
      [(20959, 2), (20960, 2), (20961, 2)])

/-- Fully split scalar CSR row 137154, above 236723. -/
theorem row_137154 : ordinaryPi (FullData.A.row (137154 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 236723) := ⟨Elkies28.K28Q008.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137154 : Fin 149155) 236723
    Elkies28.K28Q008.datum348.translatedRoot Elkies28.K28Q008.datum349.translatedRoot Elkies28.K28Q008.datum350.translatedRoot
    Elkies28.K28Q008.datum348.exponent Elkies28.K28Q008.datum349.exponent Elkies28.K28Q008.datum350.exponent
    Elkies28.K28Q008.datum348.root Elkies28.K28Q008.datum349.root Elkies28.K28Q008.datum350.root
    20965 20966 20967
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum348 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum348 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum348 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum349 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum349 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum349 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum350 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum350 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum350 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20967, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137154) =
      [(20965, 2), (20966, 2), (20967, 2)])

/-- Fully split scalar CSR row 137155, above 236771. -/
theorem row_137155 : ordinaryPi (FullData.A.row (137155 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 236771) := ⟨Elkies28.K28Q008.datum353.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137155 : Fin 149155) 236771
    Elkies28.K28Q008.datum353.translatedRoot Elkies28.K28Q008.datum354.translatedRoot Elkies28.K28Q008.datum355.translatedRoot
    Elkies28.K28Q008.datum353.exponent Elkies28.K28Q008.datum354.exponent Elkies28.K28Q008.datum355.exponent
    Elkies28.K28Q008.datum353.root Elkies28.K28Q008.datum354.root Elkies28.K28Q008.datum355.root
    20970 20971 20972
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum353 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum353 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum353 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum354 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum354 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum354 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum355 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum355 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum355 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20972, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137155) =
      [(20970, 2), (20971, 2), (20972, 2)])

/-- Fully split scalar CSR row 137156, above 236869. -/
theorem row_137156 : ordinaryPi (FullData.A.row (137156 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 236869) := ⟨Elkies28.K28Q008.datum358.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137156 : Fin 149155) 236869
    Elkies28.K28Q008.datum358.translatedRoot Elkies28.K28Q008.datum359.translatedRoot Elkies28.K28Q008.datum360.translatedRoot
    Elkies28.K28Q008.datum358.exponent Elkies28.K28Q008.datum359.exponent Elkies28.K28Q008.datum360.exponent
    Elkies28.K28Q008.datum358.root Elkies28.K28Q008.datum359.root Elkies28.K28Q008.datum360.root
    20975 20976 20977
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum358 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum358 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum358 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20975, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum359 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum359 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum359 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum360 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum360 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum360 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20977, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137156) =
      [(20975, 2), (20976, 2), (20977, 2)])

/-- Fully split scalar CSR row 137157, above 236909. -/
theorem row_137157 : ordinaryPi (FullData.A.row (137157 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 236909) := ⟨Elkies28.K28Q008.datum364.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137157 : Fin 149155) 236909
    Elkies28.K28Q008.datum364.translatedRoot Elkies28.K28Q008.datum365.translatedRoot Elkies28.K28Q008.datum366.translatedRoot
    Elkies28.K28Q008.datum364.exponent Elkies28.K28Q008.datum365.exponent Elkies28.K28Q008.datum366.exponent
    Elkies28.K28Q008.datum364.root Elkies28.K28Q008.datum365.root Elkies28.K28Q008.datum366.root
    20981 20982 20983
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum364 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum364 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum364 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum365 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum365 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum365 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20982, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum366 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum366 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum366 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20983, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137157) =
      [(20981, 2), (20982, 2), (20983, 2)])

/-- Fully split scalar CSR row 137158, above 237143. -/
theorem row_137158 : ordinaryPi (FullData.A.row (137158 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 237143) := ⟨Elkies28.K28Q008.datum376.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137158 : Fin 149155) 237143
    Elkies28.K28Q008.datum376.translatedRoot Elkies28.K28Q008.datum377.translatedRoot Elkies28.K28Q008.datum378.translatedRoot
    Elkies28.K28Q008.datum376.exponent Elkies28.K28Q008.datum377.exponent Elkies28.K28Q008.datum378.exponent
    Elkies28.K28Q008.datum376.root Elkies28.K28Q008.datum377.root Elkies28.K28Q008.datum378.root
    20993 20994 20995
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum376 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum376 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum376 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum377 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum377 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum377 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum378 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum378 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum378 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20995, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137158) =
      [(20993, 2), (20994, 2), (20995, 2)])

/-- Fully split scalar CSR row 137159, above 237163. -/
theorem row_137159 : ordinaryPi (FullData.A.row (137159 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 237163) := ⟨Elkies28.K28Q008.datum381.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137159 : Fin 149155) 237163
    Elkies28.K28Q008.datum381.translatedRoot Elkies28.K28Q008.datum382.translatedRoot Elkies28.K28Q008.datum383.translatedRoot
    Elkies28.K28Q008.datum381.exponent Elkies28.K28Q008.datum382.exponent Elkies28.K28Q008.datum383.exponent
    Elkies28.K28Q008.datum381.root Elkies28.K28Q008.datum382.root Elkies28.K28Q008.datum383.root
    20998 20999 21000
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum381 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum381 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum381 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum382 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum382 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum382 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum383 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum383 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum383 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21000, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137159) =
      [(20998, 2), (20999, 2), (21000, 2)])

/-- Fully split scalar CSR row 137160, above 237271. -/
theorem row_137160 : ordinaryPi (FullData.A.row (137160 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 237271) := ⟨Elkies28.K28Q008.datum387.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137160 : Fin 149155) 237271
    Elkies28.K28Q008.datum387.translatedRoot Elkies28.K28Q008.datum388.translatedRoot Elkies28.K28Q008.datum389.translatedRoot
    Elkies28.K28Q008.datum387.exponent Elkies28.K28Q008.datum388.exponent Elkies28.K28Q008.datum389.exponent
    Elkies28.K28Q008.datum387.root Elkies28.K28Q008.datum388.root Elkies28.K28Q008.datum389.root
    21004 21005 21006
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum387 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum387 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum387 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum388 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum388 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum388 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum389 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum389 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum389 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21006, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137160) =
      [(21004, 2), (21005, 2), (21006, 2)])

/-- Fully split scalar CSR row 137161, above 237313. -/
theorem row_137161 : ordinaryPi (FullData.A.row (137161 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 237313) := ⟨Elkies28.K28Q008.datum392.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137161 : Fin 149155) 237313
    Elkies28.K28Q008.datum392.translatedRoot Elkies28.K28Q008.datum393.translatedRoot Elkies28.K28Q008.datum394.translatedRoot
    Elkies28.K28Q008.datum392.exponent Elkies28.K28Q008.datum393.exponent Elkies28.K28Q008.datum394.exponent
    Elkies28.K28Q008.datum392.root Elkies28.K28Q008.datum393.root Elkies28.K28Q008.datum394.root
    21009 21010 21011
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum392 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum392 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum392 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21009, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum393 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum393 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum393 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum394 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum394 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum394 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21011, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137161) =
      [(21009, 2), (21010, 2), (21011, 2)])

/-- Fully split scalar CSR row 137162, above 237373. -/
theorem row_137162 : ordinaryPi (FullData.A.row (137162 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 237373) := ⟨Elkies28.K28Q008.datum397.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137162 : Fin 149155) 237373
    Elkies28.K28Q008.datum397.translatedRoot Elkies28.K28Q008.datum398.translatedRoot Elkies28.K28Q008.datum399.translatedRoot
    Elkies28.K28Q008.datum397.exponent Elkies28.K28Q008.datum398.exponent Elkies28.K28Q008.datum399.exponent
    Elkies28.K28Q008.datum397.root Elkies28.K28Q008.datum398.root Elkies28.K28Q008.datum399.root
    21014 21015 21016
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum397 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum397 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum397 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum398 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum398 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum398 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21015, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum399 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum399 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum399 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21016, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137162) =
      [(21014, 2), (21015, 2), (21016, 2)])

/-- Fully split scalar CSR row 137163, above 237691. -/
theorem row_137163 : ordinaryPi (FullData.A.row (137163 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 237691) := ⟨Elkies28.K28Q009.datum010.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137163 : Fin 149155) 237691
    Elkies28.K28Q009.datum010.translatedRoot Elkies28.K28Q009.datum011.translatedRoot Elkies28.K28Q009.datum012.translatedRoot
    Elkies28.K28Q009.datum010.exponent Elkies28.K28Q009.datum011.exponent Elkies28.K28Q009.datum012.exponent
    Elkies28.K28Q009.datum010.root Elkies28.K28Q009.datum011.root Elkies28.K28Q009.datum012.root
    21027 21028 21029
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum010 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum010 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum010 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum011 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum011 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum011 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum012 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum012 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum012 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21029, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137163) =
      [(21027, 2), (21028, 2), (21029, 2)])

/-- Fully split scalar CSR row 137164, above 237767. -/
theorem row_137164 : ordinaryPi (FullData.A.row (137164 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 237767) := ⟨Elkies28.K28Q009.datum017.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137164 : Fin 149155) 237767
    Elkies28.K28Q009.datum017.translatedRoot Elkies28.K28Q009.datum018.translatedRoot Elkies28.K28Q009.datum019.translatedRoot
    Elkies28.K28Q009.datum017.exponent Elkies28.K28Q009.datum018.exponent Elkies28.K28Q009.datum019.exponent
    Elkies28.K28Q009.datum017.root Elkies28.K28Q009.datum018.root Elkies28.K28Q009.datum019.root
    21034 21035 21036
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum017 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum017 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum017 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum018 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum018 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum018 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21035, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum019 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum019 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum019 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21036, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137164) =
      [(21034, 2), (21035, 2), (21036, 2)])

/-- Fully split scalar CSR row 137165, above 237791. -/
theorem row_137165 : ordinaryPi (FullData.A.row (137165 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 237791) := ⟨Elkies28.K28Q009.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137165 : Fin 149155) 237791
    Elkies28.K28Q009.datum021.translatedRoot Elkies28.K28Q009.datum022.translatedRoot Elkies28.K28Q009.datum023.translatedRoot
    Elkies28.K28Q009.datum021.exponent Elkies28.K28Q009.datum022.exponent Elkies28.K28Q009.datum023.exponent
    Elkies28.K28Q009.datum021.root Elkies28.K28Q009.datum022.root Elkies28.K28Q009.datum023.root
    21038 21039 21040
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum021 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum021 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum021 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum022 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum022 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum022 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum023 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum023 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum023 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21040, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137165) =
      [(21038, 2), (21039, 2), (21040, 2)])

/-- Fully split scalar CSR row 137166, above 237883. -/
theorem row_137166 : ordinaryPi (FullData.A.row (137166 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 237883) := ⟨Elkies28.K28Q009.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137166 : Fin 149155) 237883
    Elkies28.K28Q009.datum026.translatedRoot Elkies28.K28Q009.datum027.translatedRoot Elkies28.K28Q009.datum028.translatedRoot
    Elkies28.K28Q009.datum026.exponent Elkies28.K28Q009.datum027.exponent Elkies28.K28Q009.datum028.exponent
    Elkies28.K28Q009.datum026.root Elkies28.K28Q009.datum027.root Elkies28.K28Q009.datum028.root
    21043 21044 21045
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum026 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum026 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum026 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum027 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum027 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum027 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum028 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum028 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum028 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21045, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137166) =
      [(21043, 2), (21044, 2), (21045, 2)])

/-- Fully split scalar CSR row 137167, above 237973. -/
theorem row_137167 : ordinaryPi (FullData.A.row (137167 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 237973) := ⟨Elkies28.K28Q009.datum034.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137167 : Fin 149155) 237973
    Elkies28.K28Q009.datum034.translatedRoot Elkies28.K28Q009.datum035.translatedRoot Elkies28.K28Q009.datum036.translatedRoot
    Elkies28.K28Q009.datum034.exponent Elkies28.K28Q009.datum035.exponent Elkies28.K28Q009.datum036.exponent
    Elkies28.K28Q009.datum034.root Elkies28.K28Q009.datum035.root Elkies28.K28Q009.datum036.root
    21051 21052 21053
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum034 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum034 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum034 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum035 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum035 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum035 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum036 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum036 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum036 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21053, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137167) =
      [(21051, 2), (21052, 2), (21053, 2)])

/-- Fully split scalar CSR row 137168, above 238159. -/
theorem row_137168 : ordinaryPi (FullData.A.row (137168 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 238159) := ⟨Elkies28.K28Q009.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137168 : Fin 149155) 238159
    Elkies28.K28Q009.datum046.translatedRoot Elkies28.K28Q009.datum047.translatedRoot Elkies28.K28Q009.datum048.translatedRoot
    Elkies28.K28Q009.datum046.exponent Elkies28.K28Q009.datum047.exponent Elkies28.K28Q009.datum048.exponent
    Elkies28.K28Q009.datum046.root Elkies28.K28Q009.datum047.root Elkies28.K28Q009.datum048.root
    21063 21064 21065
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum046 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum046 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum046 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21063, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum047 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum047 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum047 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum048 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum048 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum048 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21065, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137168) =
      [(21063, 2), (21064, 2), (21065, 2)])

/-- Fully split scalar CSR row 137169, above 238207. -/
theorem row_137169 : ordinaryPi (FullData.A.row (137169 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 238207) := ⟨Elkies28.K28Q009.datum052.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137169 : Fin 149155) 238207
    Elkies28.K28Q009.datum052.translatedRoot Elkies28.K28Q009.datum053.translatedRoot Elkies28.K28Q009.datum054.translatedRoot
    Elkies28.K28Q009.datum052.exponent Elkies28.K28Q009.datum053.exponent Elkies28.K28Q009.datum054.exponent
    Elkies28.K28Q009.datum052.root Elkies28.K28Q009.datum053.root Elkies28.K28Q009.datum054.root
    21069 21070 21071
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum052 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum052 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum052 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum053 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum053 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum053 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum054 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum054 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum054 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21071, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137169) =
      [(21069, 2), (21070, 2), (21071, 2)])

/-- Fully split scalar CSR row 137170, above 238291. -/
theorem row_137170 : ordinaryPi (FullData.A.row (137170 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 238291) := ⟨Elkies28.K28Q009.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137170 : Fin 149155) 238291
    Elkies28.K28Q009.datum061.translatedRoot Elkies28.K28Q009.datum062.translatedRoot Elkies28.K28Q009.datum063.translatedRoot
    Elkies28.K28Q009.datum061.exponent Elkies28.K28Q009.datum062.exponent Elkies28.K28Q009.datum063.exponent
    Elkies28.K28Q009.datum061.root Elkies28.K28Q009.datum062.root Elkies28.K28Q009.datum063.root
    21078 21079 21080
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum061 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum061 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum061 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum062 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum062 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum062 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum063 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum063 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum063 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21080, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137170) =
      [(21078, 2), (21079, 2), (21080, 2)])

/-- Fully split scalar CSR row 137171, above 238339. -/
theorem row_137171 : ordinaryPi (FullData.A.row (137171 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 238339) := ⟨Elkies28.K28Q009.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137171 : Fin 149155) 238339
    Elkies28.K28Q009.datum066.translatedRoot Elkies28.K28Q009.datum067.translatedRoot Elkies28.K28Q009.datum068.translatedRoot
    Elkies28.K28Q009.datum066.exponent Elkies28.K28Q009.datum067.exponent Elkies28.K28Q009.datum068.exponent
    Elkies28.K28Q009.datum066.root Elkies28.K28Q009.datum067.root Elkies28.K28Q009.datum068.root
    21083 21084 21085
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum066 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum066 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum066 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum067 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum067 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum067 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum068 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum068 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum068 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21085, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137171) =
      [(21083, 2), (21084, 2), (21085, 2)])

/-- Fully split scalar CSR row 137172, above 238361. -/
theorem row_137172 : ordinaryPi (FullData.A.row (137172 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 238361) := ⟨Elkies28.K28Q009.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137172 : Fin 149155) 238361
    Elkies28.K28Q009.datum069.translatedRoot Elkies28.K28Q009.datum070.translatedRoot Elkies28.K28Q009.datum071.translatedRoot
    Elkies28.K28Q009.datum069.exponent Elkies28.K28Q009.datum070.exponent Elkies28.K28Q009.datum071.exponent
    Elkies28.K28Q009.datum069.root Elkies28.K28Q009.datum070.root Elkies28.K28Q009.datum071.root
    21086 21087 21088
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum069 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum069 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum069 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum070 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum070 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum070 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum071 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum071 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum071 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21088, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137172) =
      [(21086, 2), (21087, 2), (21088, 2)])

/-- Fully split scalar CSR row 137173, above 238369. -/
theorem row_137173 : ordinaryPi (FullData.A.row (137173 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 238369) := ⟨Elkies28.K28Q009.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137173 : Fin 149155) 238369
    Elkies28.K28Q009.datum072.translatedRoot Elkies28.K28Q009.datum073.translatedRoot Elkies28.K28Q009.datum074.translatedRoot
    Elkies28.K28Q009.datum072.exponent Elkies28.K28Q009.datum073.exponent Elkies28.K28Q009.datum074.exponent
    Elkies28.K28Q009.datum072.root Elkies28.K28Q009.datum073.root Elkies28.K28Q009.datum074.root
    21089 21090 21091
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum072 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum072 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum072 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21089, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum073 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum073 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum073 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum074 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum074 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum074 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21091, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137173) =
      [(21089, 2), (21090, 2), (21091, 2)])

/-- Fully split scalar CSR row 137174, above 238451. -/
theorem row_137174 : ordinaryPi (FullData.A.row (137174 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 238451) := ⟨Elkies28.K28Q009.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137174 : Fin 149155) 238451
    Elkies28.K28Q009.datum079.translatedRoot Elkies28.K28Q009.datum080.translatedRoot Elkies28.K28Q009.datum081.translatedRoot
    Elkies28.K28Q009.datum079.exponent Elkies28.K28Q009.datum080.exponent Elkies28.K28Q009.datum081.exponent
    Elkies28.K28Q009.datum079.root Elkies28.K28Q009.datum080.root Elkies28.K28Q009.datum081.root
    21096 21097 21098
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum079 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum079 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum079 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum080 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum080 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum080 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum081 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum081 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum081 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21098, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137174) =
      [(21096, 2), (21097, 2), (21098, 2)])

/-- Fully split scalar CSR row 137175, above 238499. -/
theorem row_137175 : ordinaryPi (FullData.A.row (137175 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 238499) := ⟨Elkies28.K28Q009.datum086.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137175 : Fin 149155) 238499
    Elkies28.K28Q009.datum086.translatedRoot Elkies28.K28Q009.datum087.translatedRoot Elkies28.K28Q009.datum088.translatedRoot
    Elkies28.K28Q009.datum086.exponent Elkies28.K28Q009.datum087.exponent Elkies28.K28Q009.datum088.exponent
    Elkies28.K28Q009.datum086.root Elkies28.K28Q009.datum087.root Elkies28.K28Q009.datum088.root
    21103 21104 21105
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum086 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum086 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum086 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum087 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum087 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum087 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum088 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum088 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum088 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21105, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137175) =
      [(21103, 2), (21104, 2), (21105, 2)])

/-- Fully split scalar CSR row 137176, above 238547. -/
theorem row_137176 : ordinaryPi (FullData.A.row (137176 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 238547) := ⟨Elkies28.K28Q009.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137176 : Fin 149155) 238547
    Elkies28.K28Q009.datum090.translatedRoot Elkies28.K28Q009.datum091.translatedRoot Elkies28.K28Q009.datum092.translatedRoot
    Elkies28.K28Q009.datum090.exponent Elkies28.K28Q009.datum091.exponent Elkies28.K28Q009.datum092.exponent
    Elkies28.K28Q009.datum090.root Elkies28.K28Q009.datum091.root Elkies28.K28Q009.datum092.root
    21107 21108 21109
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum090 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum090 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum090 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum091 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum091 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum091 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum092 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum092 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum092 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21109, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137176) =
      [(21107, 2), (21108, 2), (21109, 2)])

/-- Fully split scalar CSR row 137177, above 238573. -/
theorem row_137177 : ordinaryPi (FullData.A.row (137177 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 238573) := ⟨Elkies28.K28Q009.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137177 : Fin 149155) 238573
    Elkies28.K28Q009.datum093.translatedRoot Elkies28.K28Q009.datum094.translatedRoot Elkies28.K28Q009.datum095.translatedRoot
    Elkies28.K28Q009.datum093.exponent Elkies28.K28Q009.datum094.exponent Elkies28.K28Q009.datum095.exponent
    Elkies28.K28Q009.datum093.root Elkies28.K28Q009.datum094.root Elkies28.K28Q009.datum095.root
    21110 21111 21112
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum093 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum093 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum093 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum094 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum094 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum094 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum095 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum095 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum095 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21112, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137177) =
      [(21110, 2), (21111, 2), (21112, 2)])

/-- Fully split scalar CSR row 137178, above 238681. -/
theorem row_137178 : ordinaryPi (FullData.A.row (137178 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 238681) := ⟨Elkies28.K28Q009.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137178 : Fin 149155) 238681
    Elkies28.K28Q009.datum099.translatedRoot Elkies28.K28Q009.datum100.translatedRoot Elkies28.K28Q009.datum101.translatedRoot
    Elkies28.K28Q009.datum099.exponent Elkies28.K28Q009.datum100.exponent Elkies28.K28Q009.datum101.exponent
    Elkies28.K28Q009.datum099.root Elkies28.K28Q009.datum100.root Elkies28.K28Q009.datum101.root
    21116 21117 21118
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum099 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum099 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum099 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum100 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum100 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum100 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum101 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum101 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum101 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21118, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137178) =
      [(21116, 2), (21117, 2), (21118, 2)])

/-- Fully split scalar CSR row 137179, above 238703. -/
theorem row_137179 : ordinaryPi (FullData.A.row (137179 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 238703) := ⟨Elkies28.K28Q009.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137179 : Fin 149155) 238703
    Elkies28.K28Q009.datum102.translatedRoot Elkies28.K28Q009.datum103.translatedRoot Elkies28.K28Q009.datum104.translatedRoot
    Elkies28.K28Q009.datum102.exponent Elkies28.K28Q009.datum103.exponent Elkies28.K28Q009.datum104.exponent
    Elkies28.K28Q009.datum102.root Elkies28.K28Q009.datum103.root Elkies28.K28Q009.datum104.root
    21119 21120 21121
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum102 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum102 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum102 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum103 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum103 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum103 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum104 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum104 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum104 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21121, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137179) =
      [(21119, 2), (21120, 2), (21121, 2)])

/-- Fully split scalar CSR row 137180, above 238829. -/
theorem row_137180 : ordinaryPi (FullData.A.row (137180 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 238829) := ⟨Elkies28.K28Q009.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137180 : Fin 149155) 238829
    Elkies28.K28Q009.datum110.translatedRoot Elkies28.K28Q009.datum111.translatedRoot Elkies28.K28Q009.datum112.translatedRoot
    Elkies28.K28Q009.datum110.exponent Elkies28.K28Q009.datum111.exponent Elkies28.K28Q009.datum112.exponent
    Elkies28.K28Q009.datum110.root Elkies28.K28Q009.datum111.root Elkies28.K28Q009.datum112.root
    21127 21128 21129
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum110 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum110 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum110 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum111 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum111 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum111 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum112 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum112 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum112 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21129, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137180) =
      [(21127, 2), (21128, 2), (21129, 2)])

/-- Fully split scalar CSR row 137181, above 238841. -/
theorem row_137181 : ordinaryPi (FullData.A.row (137181 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 238841) := ⟨Elkies28.K28Q009.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137181 : Fin 149155) 238841
    Elkies28.K28Q009.datum114.translatedRoot Elkies28.K28Q009.datum115.translatedRoot Elkies28.K28Q009.datum116.translatedRoot
    Elkies28.K28Q009.datum114.exponent Elkies28.K28Q009.datum115.exponent Elkies28.K28Q009.datum116.exponent
    Elkies28.K28Q009.datum114.root Elkies28.K28Q009.datum115.root Elkies28.K28Q009.datum116.root
    21131 21132 21133
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum114 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum114 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum114 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum115 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum115 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum115 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum116 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum116 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum116 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21133, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137181) =
      [(21131, 2), (21132, 2), (21133, 2)])

/-- Fully split scalar CSR row 137182, above 238877. -/
theorem row_137182 : ordinaryPi (FullData.A.row (137182 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 238877) := ⟨Elkies28.K28Q009.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137182 : Fin 149155) 238877
    Elkies28.K28Q009.datum117.translatedRoot Elkies28.K28Q009.datum118.translatedRoot Elkies28.K28Q009.datum119.translatedRoot
    Elkies28.K28Q009.datum117.exponent Elkies28.K28Q009.datum118.exponent Elkies28.K28Q009.datum119.exponent
    Elkies28.K28Q009.datum117.root Elkies28.K28Q009.datum118.root Elkies28.K28Q009.datum119.root
    21134 21135 21136
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum117 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum117 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum117 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum118 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum118 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum118 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum119 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum119 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum119 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21136, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137182) =
      [(21134, 2), (21135, 2), (21136, 2)])

/-- Fully split scalar CSR row 137183, above 238897. -/
theorem row_137183 : ordinaryPi (FullData.A.row (137183 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 238897) := ⟨Elkies28.K28Q009.datum121.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137183 : Fin 149155) 238897
    Elkies28.K28Q009.datum121.translatedRoot Elkies28.K28Q009.datum122.translatedRoot Elkies28.K28Q009.datum123.translatedRoot
    Elkies28.K28Q009.datum121.exponent Elkies28.K28Q009.datum122.exponent Elkies28.K28Q009.datum123.exponent
    Elkies28.K28Q009.datum121.root Elkies28.K28Q009.datum122.root Elkies28.K28Q009.datum123.root
    21138 21139 21140
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum121 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum121 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum121 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum122 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum122 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum122 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum123 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum123 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum123 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21140, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137183) =
      [(21138, 2), (21139, 2), (21140, 2)])

/-- Fully split scalar CSR row 137184, above 238919. -/
theorem row_137184 : ordinaryPi (FullData.A.row (137184 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 238919) := ⟨Elkies28.K28Q009.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137184 : Fin 149155) 238919
    Elkies28.K28Q009.datum124.translatedRoot Elkies28.K28Q009.datum125.translatedRoot Elkies28.K28Q009.datum126.translatedRoot
    Elkies28.K28Q009.datum124.exponent Elkies28.K28Q009.datum125.exponent Elkies28.K28Q009.datum126.exponent
    Elkies28.K28Q009.datum124.root Elkies28.K28Q009.datum125.root Elkies28.K28Q009.datum126.root
    21141 21142 21143
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum124 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum124 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum124 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum125 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum125 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum125 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum126 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum126 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum126 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21143, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137184) =
      [(21141, 2), (21142, 2), (21143, 2)])

/-- Fully split scalar CSR row 137185, above 238921. -/
theorem row_137185 : ordinaryPi (FullData.A.row (137185 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 238921) := ⟨Elkies28.K28Q009.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137185 : Fin 149155) 238921
    Elkies28.K28Q009.datum127.translatedRoot Elkies28.K28Q009.datum128.translatedRoot Elkies28.K28Q009.datum129.translatedRoot
    Elkies28.K28Q009.datum127.exponent Elkies28.K28Q009.datum128.exponent Elkies28.K28Q009.datum129.exponent
    Elkies28.K28Q009.datum127.root Elkies28.K28Q009.datum128.root Elkies28.K28Q009.datum129.root
    21144 21145 21146
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum127 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum127 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum127 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum128 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum128 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum128 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum129 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum129 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum129 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21146, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137185) =
      [(21144, 2), (21145, 2), (21146, 2)])

/-- Fully split scalar CSR row 137186, above 238939. -/
theorem row_137186 : ordinaryPi (FullData.A.row (137186 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 238939) := ⟨Elkies28.K28Q009.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137186 : Fin 149155) 238939
    Elkies28.K28Q009.datum130.translatedRoot Elkies28.K28Q009.datum131.translatedRoot Elkies28.K28Q009.datum132.translatedRoot
    Elkies28.K28Q009.datum130.exponent Elkies28.K28Q009.datum131.exponent Elkies28.K28Q009.datum132.exponent
    Elkies28.K28Q009.datum130.root Elkies28.K28Q009.datum131.root Elkies28.K28Q009.datum132.root
    21147 21148 21149
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum130 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum130 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum130 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum131 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum131 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum131 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum132 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum132 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum132 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21149, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137186) =
      [(21147, 2), (21148, 2), (21149, 2)])

/-- Fully split scalar CSR row 137187, above 238943. -/
theorem row_137187 : ordinaryPi (FullData.A.row (137187 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 238943) := ⟨Elkies28.K28Q009.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137187 : Fin 149155) 238943
    Elkies28.K28Q009.datum133.translatedRoot Elkies28.K28Q009.datum134.translatedRoot Elkies28.K28Q009.datum135.translatedRoot
    Elkies28.K28Q009.datum133.exponent Elkies28.K28Q009.datum134.exponent Elkies28.K28Q009.datum135.exponent
    Elkies28.K28Q009.datum133.root Elkies28.K28Q009.datum134.root Elkies28.K28Q009.datum135.root
    21150 21151 21152
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum133 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum133 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum133 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum134 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum134 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum134 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum135 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum135 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum135 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21152, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137187) =
      [(21150, 2), (21151, 2), (21152, 2)])

/-- Fully split scalar CSR row 137188, above 239023. -/
theorem row_137188 : ordinaryPi (FullData.A.row (137188 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 239023) := ⟨Elkies28.K28Q009.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137188 : Fin 149155) 239023
    Elkies28.K28Q009.datum137.translatedRoot Elkies28.K28Q009.datum138.translatedRoot Elkies28.K28Q009.datum139.translatedRoot
    Elkies28.K28Q009.datum137.exponent Elkies28.K28Q009.datum138.exponent Elkies28.K28Q009.datum139.exponent
    Elkies28.K28Q009.datum137.root Elkies28.K28Q009.datum138.root Elkies28.K28Q009.datum139.root
    21154 21155 21156
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum137 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum137 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum137 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum138 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum138 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum138 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21155, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum139 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum139 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum139 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21156, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137188) =
      [(21154, 2), (21155, 2), (21156, 2)])

/-- Fully split scalar CSR row 137189, above 239027. -/
theorem row_137189 : ordinaryPi (FullData.A.row (137189 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 239027) := ⟨Elkies28.K28Q009.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137189 : Fin 149155) 239027
    Elkies28.K28Q009.datum140.translatedRoot Elkies28.K28Q009.datum141.translatedRoot Elkies28.K28Q009.datum142.translatedRoot
    Elkies28.K28Q009.datum140.exponent Elkies28.K28Q009.datum141.exponent Elkies28.K28Q009.datum142.exponent
    Elkies28.K28Q009.datum140.root Elkies28.K28Q009.datum141.root Elkies28.K28Q009.datum142.root
    21157 21158 21159
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum140 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum140 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum140 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum141 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum141 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum141 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum142 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum142 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum142 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21159, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137189) =
      [(21157, 2), (21158, 2), (21159, 2)])

/-- Fully split scalar CSR row 137190, above 239069. -/
theorem row_137190 : ordinaryPi (FullData.A.row (137190 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 239069) := ⟨Elkies28.K28Q009.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137190 : Fin 149155) 239069
    Elkies28.K28Q009.datum143.translatedRoot Elkies28.K28Q009.datum144.translatedRoot Elkies28.K28Q009.datum145.translatedRoot
    Elkies28.K28Q009.datum143.exponent Elkies28.K28Q009.datum144.exponent Elkies28.K28Q009.datum145.exponent
    Elkies28.K28Q009.datum143.root Elkies28.K28Q009.datum144.root Elkies28.K28Q009.datum145.root
    21160 21161 21162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum143 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum143 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum143 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum144 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum144 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum144 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum145 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum145 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum145 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137190) =
      [(21160, 2), (21161, 2), (21162, 2)])

/-- Fully split scalar CSR row 137191, above 239119. -/
theorem row_137191 : ordinaryPi (FullData.A.row (137191 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 239119) := ⟨Elkies28.K28Q009.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137191 : Fin 149155) 239119
    Elkies28.K28Q009.datum147.translatedRoot Elkies28.K28Q009.datum148.translatedRoot Elkies28.K28Q009.datum149.translatedRoot
    Elkies28.K28Q009.datum147.exponent Elkies28.K28Q009.datum148.exponent Elkies28.K28Q009.datum149.exponent
    Elkies28.K28Q009.datum147.root Elkies28.K28Q009.datum148.root Elkies28.K28Q009.datum149.root
    21164 21165 21166
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum147 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum147 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum147 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum148 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum148 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum148 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum149 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum149 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum149 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21166, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137191) =
      [(21164, 2), (21165, 2), (21166, 2)])

/-- Fully split scalar CSR row 137192, above 239147. -/
theorem row_137192 : ordinaryPi (FullData.A.row (137192 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 239147) := ⟨Elkies28.K28Q009.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137192 : Fin 149155) 239147
    Elkies28.K28Q009.datum150.translatedRoot Elkies28.K28Q009.datum151.translatedRoot Elkies28.K28Q009.datum152.translatedRoot
    Elkies28.K28Q009.datum150.exponent Elkies28.K28Q009.datum151.exponent Elkies28.K28Q009.datum152.exponent
    Elkies28.K28Q009.datum150.root Elkies28.K28Q009.datum151.root Elkies28.K28Q009.datum152.root
    21167 21168 21169
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum150 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum150 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum150 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21167, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum151 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum151 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum151 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum152 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum152 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum152 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21169, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137192) =
      [(21167, 2), (21168, 2), (21169, 2)])

/-- Fully split scalar CSR row 137193, above 239297. -/
theorem row_137193 : ordinaryPi (FullData.A.row (137193 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 239297) := ⟨Elkies28.K28Q009.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137193 : Fin 149155) 239297
    Elkies28.K28Q009.datum160.translatedRoot Elkies28.K28Q009.datum161.translatedRoot Elkies28.K28Q009.datum162.translatedRoot
    Elkies28.K28Q009.datum160.exponent Elkies28.K28Q009.datum161.exponent Elkies28.K28Q009.datum162.exponent
    Elkies28.K28Q009.datum160.root Elkies28.K28Q009.datum161.root Elkies28.K28Q009.datum162.root
    21177 21178 21179
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum160 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum160 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum160 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum161 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum161 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum161 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum162 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum162 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum162 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21179, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137193) =
      [(21177, 2), (21178, 2), (21179, 2)])

/-- Fully split scalar CSR row 137194, above 239357. -/
theorem row_137194 : ordinaryPi (FullData.A.row (137194 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 239357) := ⟨Elkies28.K28Q009.datum166.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137194 : Fin 149155) 239357
    Elkies28.K28Q009.datum166.translatedRoot Elkies28.K28Q009.datum167.translatedRoot Elkies28.K28Q009.datum168.translatedRoot
    Elkies28.K28Q009.datum166.exponent Elkies28.K28Q009.datum167.exponent Elkies28.K28Q009.datum168.exponent
    Elkies28.K28Q009.datum166.root Elkies28.K28Q009.datum167.root Elkies28.K28Q009.datum168.root
    21183 21184 21185
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum166 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum166 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum166 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum167 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum167 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum167 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum168 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum168 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum168 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21185, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137194) =
      [(21183, 2), (21184, 2), (21185, 2)])

/-- Fully split scalar CSR row 137195, above 239383. -/
theorem row_137195 : ordinaryPi (FullData.A.row (137195 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 239383) := ⟨Elkies28.K28Q009.datum169.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137195 : Fin 149155) 239383
    Elkies28.K28Q009.datum169.translatedRoot Elkies28.K28Q009.datum170.translatedRoot Elkies28.K28Q009.datum171.translatedRoot
    Elkies28.K28Q009.datum169.exponent Elkies28.K28Q009.datum170.exponent Elkies28.K28Q009.datum171.exponent
    Elkies28.K28Q009.datum169.root Elkies28.K28Q009.datum170.root Elkies28.K28Q009.datum171.root
    21186 21187 21188
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum169 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum169 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum169 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum170 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum170 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum170 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum171 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum171 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum171 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21188, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137195) =
      [(21186, 2), (21187, 2), (21188, 2)])

/-- Fully split scalar CSR row 137196, above 239489. -/
theorem row_137196 : ordinaryPi (FullData.A.row (137196 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 239489) := ⟨Elkies28.K28Q009.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137196 : Fin 149155) 239489
    Elkies28.K28Q009.datum179.translatedRoot Elkies28.K28Q009.datum180.translatedRoot Elkies28.K28Q009.datum181.translatedRoot
    Elkies28.K28Q009.datum179.exponent Elkies28.K28Q009.datum180.exponent Elkies28.K28Q009.datum181.exponent
    Elkies28.K28Q009.datum179.root Elkies28.K28Q009.datum180.root Elkies28.K28Q009.datum181.root
    21196 21197 21198
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum179 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum179 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum179 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum180 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum180 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum180 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum181 ∈ Elkies28.K28C105.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum181 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum181 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21198, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137196) =
      [(21196, 2), (21197, 2), (21198, 2)])

/-- Fully split scalar CSR row 137197, above 239527. -/
theorem row_137197 : ordinaryPi (FullData.A.row (137197 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 239527) := ⟨Elkies28.K28Q009.datum183.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137197 : Fin 149155) 239527
    Elkies28.K28Q009.datum183.translatedRoot Elkies28.K28Q009.datum184.translatedRoot Elkies28.K28Q009.datum185.translatedRoot
    Elkies28.K28Q009.datum183.exponent Elkies28.K28Q009.datum184.exponent Elkies28.K28Q009.datum185.exponent
    Elkies28.K28Q009.datum183.root Elkies28.K28Q009.datum184.root Elkies28.K28Q009.datum185.root
    21200 21201 21202
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum183 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum183 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum183 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21200, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum184 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum184 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum184 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21201, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum185 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum185 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum185 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21202, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137197) =
      [(21200, 2), (21201, 2), (21202, 2)])

/-- Fully split scalar CSR row 137198, above 239633. -/
theorem row_137198 : ordinaryPi (FullData.A.row (137198 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 239633) := ⟨Elkies28.K28Q009.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137198 : Fin 149155) 239633
    Elkies28.K28Q009.datum190.translatedRoot Elkies28.K28Q009.datum191.translatedRoot Elkies28.K28Q009.datum192.translatedRoot
    Elkies28.K28Q009.datum190.exponent Elkies28.K28Q009.datum191.exponent Elkies28.K28Q009.datum192.exponent
    Elkies28.K28Q009.datum190.root Elkies28.K28Q009.datum191.root Elkies28.K28Q009.datum192.root
    21207 21208 21209
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum190 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum190 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum190 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum191 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum191 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum191 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum192 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum192 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum192 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21209, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137198) =
      [(21207, 2), (21208, 2), (21209, 2)])

/-- Fully split scalar CSR row 137199, above 239753. -/
theorem row_137199 : ordinaryPi (FullData.A.row (137199 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 239753) := ⟨Elkies28.K28Q009.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137199 : Fin 149155) 239753
    Elkies28.K28Q009.datum198.translatedRoot Elkies28.K28Q009.datum199.translatedRoot Elkies28.K28Q009.datum200.translatedRoot
    Elkies28.K28Q009.datum198.exponent Elkies28.K28Q009.datum199.exponent Elkies28.K28Q009.datum200.exponent
    Elkies28.K28Q009.datum198.root Elkies28.K28Q009.datum199.root Elkies28.K28Q009.datum200.root
    21215 21216 21217
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum198 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum198 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum198 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21215, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum199 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum199 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum199 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum200 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum200 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum200 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21217, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137199) =
      [(21215, 2), (21216, 2), (21217, 2)])

/-- Fully split scalar CSR row 137200, above 239843. -/
theorem row_137200 : ordinaryPi (FullData.A.row (137200 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 239843) := ⟨Elkies28.K28Q009.datum203.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137200 : Fin 149155) 239843
    Elkies28.K28Q009.datum203.translatedRoot Elkies28.K28Q009.datum204.translatedRoot Elkies28.K28Q009.datum205.translatedRoot
    Elkies28.K28Q009.datum203.exponent Elkies28.K28Q009.datum204.exponent Elkies28.K28Q009.datum205.exponent
    Elkies28.K28Q009.datum203.root Elkies28.K28Q009.datum204.root Elkies28.K28Q009.datum205.root
    21220 21221 21222
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum203 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum203 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum203 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum204 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum204 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum204 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum205 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum205 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum205 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21222, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137200) =
      [(21220, 2), (21221, 2), (21222, 2)])

/-- Fully split scalar CSR row 137201, above 239893. -/
theorem row_137201 : ordinaryPi (FullData.A.row (137201 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 239893) := ⟨Elkies28.K28Q009.datum210.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137201 : Fin 149155) 239893
    Elkies28.K28Q009.datum210.translatedRoot Elkies28.K28Q009.datum211.translatedRoot Elkies28.K28Q009.datum212.translatedRoot
    Elkies28.K28Q009.datum210.exponent Elkies28.K28Q009.datum211.exponent Elkies28.K28Q009.datum212.exponent
    Elkies28.K28Q009.datum210.root Elkies28.K28Q009.datum211.root Elkies28.K28Q009.datum212.root
    21227 21228 21229
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum210 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum210 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum210 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum211 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum211 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum211 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21228, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum212 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum212 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum212 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21229, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137201) =
      [(21227, 2), (21228, 2), (21229, 2)])

/-- Fully split scalar CSR row 137202, above 239929. -/
theorem row_137202 : ordinaryPi (FullData.A.row (137202 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 239929) := ⟨Elkies28.K28Q009.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137202 : Fin 149155) 239929
    Elkies28.K28Q009.datum213.translatedRoot Elkies28.K28Q009.datum214.translatedRoot Elkies28.K28Q009.datum215.translatedRoot
    Elkies28.K28Q009.datum213.exponent Elkies28.K28Q009.datum214.exponent Elkies28.K28Q009.datum215.exponent
    Elkies28.K28Q009.datum213.root Elkies28.K28Q009.datum214.root Elkies28.K28Q009.datum215.root
    21230 21231 21232
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum213 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum213 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum213 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum214 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum214 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum214 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum215 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum215 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum215 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21232, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137202) =
      [(21230, 2), (21231, 2), (21232, 2)])

/-- Fully split scalar CSR row 137203, above 239947. -/
theorem row_137203 : ordinaryPi (FullData.A.row (137203 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 239947) := ⟨Elkies28.K28Q009.datum216.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137203 : Fin 149155) 239947
    Elkies28.K28Q009.datum216.translatedRoot Elkies28.K28Q009.datum217.translatedRoot Elkies28.K28Q009.datum218.translatedRoot
    Elkies28.K28Q009.datum216.exponent Elkies28.K28Q009.datum217.exponent Elkies28.K28Q009.datum218.exponent
    Elkies28.K28Q009.datum216.root Elkies28.K28Q009.datum217.root Elkies28.K28Q009.datum218.root
    21233 21234 21235
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum216 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum216 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum216 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum217 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum217 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum217 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum218 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum218 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum218 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21235, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137203) =
      [(21233, 2), (21234, 2), (21235, 2)])

/-- Fully split scalar CSR row 137204, above 240059. -/
theorem row_137204 : ordinaryPi (FullData.A.row (137204 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 240059) := ⟨Elkies28.K28Q009.datum227.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137204 : Fin 149155) 240059
    Elkies28.K28Q009.datum227.translatedRoot Elkies28.K28Q009.datum228.translatedRoot Elkies28.K28Q009.datum229.translatedRoot
    Elkies28.K28Q009.datum227.exponent Elkies28.K28Q009.datum228.exponent Elkies28.K28Q009.datum229.exponent
    Elkies28.K28Q009.datum227.root Elkies28.K28Q009.datum228.root Elkies28.K28Q009.datum229.root
    21244 21245 21246
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum227 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum227 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum227 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum228 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum228 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum228 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum229 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum229 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum229 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21246, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137204) =
      [(21244, 2), (21245, 2), (21246, 2)])

/-- Fully split scalar CSR row 137205, above 240169. -/
theorem row_137205 : ordinaryPi (FullData.A.row (137205 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 240169) := ⟨Elkies28.K28Q009.datum237.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137205 : Fin 149155) 240169
    Elkies28.K28Q009.datum237.translatedRoot Elkies28.K28Q009.datum238.translatedRoot Elkies28.K28Q009.datum239.translatedRoot
    Elkies28.K28Q009.datum237.exponent Elkies28.K28Q009.datum238.exponent Elkies28.K28Q009.datum239.exponent
    Elkies28.K28Q009.datum237.root Elkies28.K28Q009.datum238.root Elkies28.K28Q009.datum239.root
    21254 21255 21256
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum237 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum237 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum237 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum238 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum238 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum238 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum239 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum239 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum239 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21256, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137205) =
      [(21254, 2), (21255, 2), (21256, 2)])

/-- Fully split scalar CSR row 137206, above 240283. -/
theorem row_137206 : ordinaryPi (FullData.A.row (137206 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 240283) := ⟨Elkies28.K28Q009.datum247.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137206 : Fin 149155) 240283
    Elkies28.K28Q009.datum247.translatedRoot Elkies28.K28Q009.datum248.translatedRoot Elkies28.K28Q009.datum249.translatedRoot
    Elkies28.K28Q009.datum247.exponent Elkies28.K28Q009.datum248.exponent Elkies28.K28Q009.datum249.exponent
    Elkies28.K28Q009.datum247.root Elkies28.K28Q009.datum248.root Elkies28.K28Q009.datum249.root
    21264 21265 21266
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum247 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum247 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum247 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum248 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum248 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum248 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum249 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum249 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum249 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21266, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137206) =
      [(21264, 2), (21265, 2), (21266, 2)])

/-- Fully split scalar CSR row 137207, above 240319. -/
theorem row_137207 : ordinaryPi (FullData.A.row (137207 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 240319) := ⟨Elkies28.K28Q009.datum251.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137207 : Fin 149155) 240319
    Elkies28.K28Q009.datum251.translatedRoot Elkies28.K28Q009.datum252.translatedRoot Elkies28.K28Q009.datum253.translatedRoot
    Elkies28.K28Q009.datum251.exponent Elkies28.K28Q009.datum252.exponent Elkies28.K28Q009.datum253.exponent
    Elkies28.K28Q009.datum251.root Elkies28.K28Q009.datum252.root Elkies28.K28Q009.datum253.root
    21268 21269 21270
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum251 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum251 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum251 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum252 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum252 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum252 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21269, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum253 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum253 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum253 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21270, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137207) =
      [(21268, 2), (21269, 2), (21270, 2)])

/-- Fully split scalar CSR row 137208, above 240341. -/
theorem row_137208 : ordinaryPi (FullData.A.row (137208 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 240341) := ⟨Elkies28.K28Q009.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137208 : Fin 149155) 240341
    Elkies28.K28Q009.datum254.translatedRoot Elkies28.K28Q009.datum255.translatedRoot Elkies28.K28Q009.datum256.translatedRoot
    Elkies28.K28Q009.datum254.exponent Elkies28.K28Q009.datum255.exponent Elkies28.K28Q009.datum256.exponent
    Elkies28.K28Q009.datum254.root Elkies28.K28Q009.datum255.root Elkies28.K28Q009.datum256.root
    21271 21272 21273
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum254 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum254 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum254 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum255 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum255 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum255 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum256 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum256 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum256 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21273, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137208) =
      [(21271, 2), (21272, 2), (21273, 2)])

/-- Fully split scalar CSR row 137209, above 240473. -/
theorem row_137209 : ordinaryPi (FullData.A.row (137209 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 240473) := ⟨Elkies28.K28Q009.datum259.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137209 : Fin 149155) 240473
    Elkies28.K28Q009.datum259.translatedRoot Elkies28.K28Q009.datum260.translatedRoot Elkies28.K28Q009.datum261.translatedRoot
    Elkies28.K28Q009.datum259.exponent Elkies28.K28Q009.datum260.exponent Elkies28.K28Q009.datum261.exponent
    Elkies28.K28Q009.datum259.root Elkies28.K28Q009.datum260.root Elkies28.K28Q009.datum261.root
    21276 21277 21278
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum259 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum259 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum259 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum260 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum260 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum260 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum261 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum261 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum261 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21278, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137209) =
      [(21276, 2), (21277, 2), (21278, 2)])

/-- Fully split scalar CSR row 137210, above 240509. -/
theorem row_137210 : ordinaryPi (FullData.A.row (137210 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 240509) := ⟨Elkies28.K28Q009.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137210 : Fin 149155) 240509
    Elkies28.K28Q009.datum264.translatedRoot Elkies28.K28Q009.datum265.translatedRoot Elkies28.K28Q009.datum266.translatedRoot
    Elkies28.K28Q009.datum264.exponent Elkies28.K28Q009.datum265.exponent Elkies28.K28Q009.datum266.exponent
    Elkies28.K28Q009.datum264.root Elkies28.K28Q009.datum265.root Elkies28.K28Q009.datum266.root
    21281 21282 21283
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum264 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum264 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum264 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum265 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum265 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum265 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum266 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum266 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum266 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21283, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137210) =
      [(21281, 2), (21282, 2), (21283, 2)])

/-- Fully split scalar CSR row 137211, above 240623. -/
theorem row_137211 : ordinaryPi (FullData.A.row (137211 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 240623) := ⟨Elkies28.K28Q009.datum271.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137211 : Fin 149155) 240623
    Elkies28.K28Q009.datum271.translatedRoot Elkies28.K28Q009.datum272.translatedRoot Elkies28.K28Q009.datum273.translatedRoot
    Elkies28.K28Q009.datum271.exponent Elkies28.K28Q009.datum272.exponent Elkies28.K28Q009.datum273.exponent
    Elkies28.K28Q009.datum271.root Elkies28.K28Q009.datum272.root Elkies28.K28Q009.datum273.root
    21288 21289 21290
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum271 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum271 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum271 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum272 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum272 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum272 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum273 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum273 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum273 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21290, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137211) =
      [(21288, 2), (21289, 2), (21290, 2)])

/-- Fully split scalar CSR row 137212, above 240719. -/
theorem row_137212 : ordinaryPi (FullData.A.row (137212 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 240719) := ⟨Elkies28.K28Q009.datum279.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137212 : Fin 149155) 240719
    Elkies28.K28Q009.datum279.translatedRoot Elkies28.K28Q009.datum280.translatedRoot Elkies28.K28Q009.datum281.translatedRoot
    Elkies28.K28Q009.datum279.exponent Elkies28.K28Q009.datum280.exponent Elkies28.K28Q009.datum281.exponent
    Elkies28.K28Q009.datum279.root Elkies28.K28Q009.datum280.root Elkies28.K28Q009.datum281.root
    21296 21297 21298
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum279 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum279 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum279 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum280 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum280 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum280 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum281 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum281 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum281 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21298, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137212) =
      [(21296, 2), (21297, 2), (21298, 2)])

/-- Fully split scalar CSR row 137213, above 240739. -/
theorem row_137213 : ordinaryPi (FullData.A.row (137213 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 240739) := ⟨Elkies28.K28Q009.datum282.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137213 : Fin 149155) 240739
    Elkies28.K28Q009.datum282.translatedRoot Elkies28.K28Q009.datum283.translatedRoot Elkies28.K28Q009.datum284.translatedRoot
    Elkies28.K28Q009.datum282.exponent Elkies28.K28Q009.datum283.exponent Elkies28.K28Q009.datum284.exponent
    Elkies28.K28Q009.datum282.root Elkies28.K28Q009.datum283.root Elkies28.K28Q009.datum284.root
    21299 21300 21301
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum282 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum282 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum282 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21299, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum283 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum283 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum283 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum284 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum284 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum284 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21301, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137213) =
      [(21299, 2), (21300, 2), (21301, 2)])

/-- Fully split scalar CSR row 137214, above 240763. -/
theorem row_137214 : ordinaryPi (FullData.A.row (137214 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 240763) := ⟨Elkies28.K28Q009.datum286.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137214 : Fin 149155) 240763
    Elkies28.K28Q009.datum286.translatedRoot Elkies28.K28Q009.datum287.translatedRoot Elkies28.K28Q009.datum288.translatedRoot
    Elkies28.K28Q009.datum286.exponent Elkies28.K28Q009.datum287.exponent Elkies28.K28Q009.datum288.exponent
    Elkies28.K28Q009.datum286.root Elkies28.K28Q009.datum287.root Elkies28.K28Q009.datum288.root
    21303 21304 21305
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum286 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum286 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum286 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum287 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum287 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum287 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum288 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum288 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum288 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21305, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137214) =
      [(21303, 2), (21304, 2), (21305, 2)])

/-- Fully split scalar CSR row 137215, above 240769. -/
theorem row_137215 : ordinaryPi (FullData.A.row (137215 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 240769) := ⟨Elkies28.K28Q009.datum289.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137215 : Fin 149155) 240769
    Elkies28.K28Q009.datum289.translatedRoot Elkies28.K28Q009.datum290.translatedRoot Elkies28.K28Q009.datum291.translatedRoot
    Elkies28.K28Q009.datum289.exponent Elkies28.K28Q009.datum290.exponent Elkies28.K28Q009.datum291.exponent
    Elkies28.K28Q009.datum289.root Elkies28.K28Q009.datum290.root Elkies28.K28Q009.datum291.root
    21306 21307 21308
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum289 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum289 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum289 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum290 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum290 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum290 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum291 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum291 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum291 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21308, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137215) =
      [(21306, 2), (21307, 2), (21308, 2)])

/-- Fully split scalar CSR row 137216, above 240899. -/
theorem row_137216 : ordinaryPi (FullData.A.row (137216 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 240899) := ⟨Elkies28.K28Q009.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137216 : Fin 149155) 240899
    Elkies28.K28Q009.datum298.translatedRoot Elkies28.K28Q009.datum299.translatedRoot Elkies28.K28Q009.datum300.translatedRoot
    Elkies28.K28Q009.datum298.exponent Elkies28.K28Q009.datum299.exponent Elkies28.K28Q009.datum300.exponent
    Elkies28.K28Q009.datum298.root Elkies28.K28Q009.datum299.root Elkies28.K28Q009.datum300.root
    21315 21316 21317
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum298 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum298 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum298 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum299 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum299 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum299 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum300 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum300 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum300 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21317, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137216) =
      [(21315, 2), (21316, 2), (21317, 2)])

/-- Fully split scalar CSR row 137217, above 240953. -/
theorem row_137217 : ordinaryPi (FullData.A.row (137217 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 240953) := ⟨Elkies28.K28Q009.datum303.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137217 : Fin 149155) 240953
    Elkies28.K28Q009.datum303.translatedRoot Elkies28.K28Q009.datum304.translatedRoot Elkies28.K28Q009.datum305.translatedRoot
    Elkies28.K28Q009.datum303.exponent Elkies28.K28Q009.datum304.exponent Elkies28.K28Q009.datum305.exponent
    Elkies28.K28Q009.datum303.root Elkies28.K28Q009.datum304.root Elkies28.K28Q009.datum305.root
    21320 21321 21322
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum303 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum303 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum303 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum304 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum304 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum304 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum305 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum305 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum305 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21322, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137217) =
      [(21320, 2), (21321, 2), (21322, 2)])

/-- Fully split scalar CSR row 137218, above 240967. -/
theorem row_137218 : ordinaryPi (FullData.A.row (137218 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 240967) := ⟨Elkies28.K28Q009.datum306.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137218 : Fin 149155) 240967
    Elkies28.K28Q009.datum306.translatedRoot Elkies28.K28Q009.datum307.translatedRoot Elkies28.K28Q009.datum308.translatedRoot
    Elkies28.K28Q009.datum306.exponent Elkies28.K28Q009.datum307.exponent Elkies28.K28Q009.datum308.exponent
    Elkies28.K28Q009.datum306.root Elkies28.K28Q009.datum307.root Elkies28.K28Q009.datum308.root
    21323 21324 21325
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum306 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum306 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum306 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21323, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum307 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum307 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum307 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21324, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum308 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum308 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum308 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21325, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137218) =
      [(21323, 2), (21324, 2), (21325, 2)])

/-- Fully split scalar CSR row 137219, above 241027. -/
theorem row_137219 : ordinaryPi (FullData.A.row (137219 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 241027) := ⟨Elkies28.K28Q009.datum310.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137219 : Fin 149155) 241027
    Elkies28.K28Q009.datum310.translatedRoot Elkies28.K28Q009.datum311.translatedRoot Elkies28.K28Q009.datum312.translatedRoot
    Elkies28.K28Q009.datum310.exponent Elkies28.K28Q009.datum311.exponent Elkies28.K28Q009.datum312.exponent
    Elkies28.K28Q009.datum310.root Elkies28.K28Q009.datum311.root Elkies28.K28Q009.datum312.root
    21327 21328 21329
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum310 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum310 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum310 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum311 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum311 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum311 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum312 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum312 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum312 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21329, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137219) =
      [(21327, 2), (21328, 2), (21329, 2)])

/-- Fully split scalar CSR row 137220, above 241093. -/
theorem row_137220 : ordinaryPi (FullData.A.row (137220 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 241093) := ⟨Elkies28.K28Q009.datum318.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137220 : Fin 149155) 241093
    Elkies28.K28Q009.datum318.translatedRoot Elkies28.K28Q009.datum319.translatedRoot Elkies28.K28Q009.datum320.translatedRoot
    Elkies28.K28Q009.datum318.exponent Elkies28.K28Q009.datum319.exponent Elkies28.K28Q009.datum320.exponent
    Elkies28.K28Q009.datum318.root Elkies28.K28Q009.datum319.root Elkies28.K28Q009.datum320.root
    21335 21336 21337
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum318 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum318 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum318 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum319 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum319 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum319 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum320 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum320 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum320 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21337, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137220) =
      [(21335, 2), (21336, 2), (21337, 2)])

/-- Fully split scalar CSR row 137221, above 241169. -/
theorem row_137221 : ordinaryPi (FullData.A.row (137221 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 241169) := ⟨Elkies28.K28Q009.datum324.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137221 : Fin 149155) 241169
    Elkies28.K28Q009.datum324.translatedRoot Elkies28.K28Q009.datum325.translatedRoot Elkies28.K28Q009.datum326.translatedRoot
    Elkies28.K28Q009.datum324.exponent Elkies28.K28Q009.datum325.exponent Elkies28.K28Q009.datum326.exponent
    Elkies28.K28Q009.datum324.root Elkies28.K28Q009.datum325.root Elkies28.K28Q009.datum326.root
    21341 21342 21343
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum324 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum324 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum324 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum325 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum325 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum325 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum326 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum326 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum326 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21343, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137221) =
      [(21341, 2), (21342, 2), (21343, 2)])

/-- Fully split scalar CSR row 137222, above 241207. -/
theorem row_137222 : ordinaryPi (FullData.A.row (137222 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 241207) := ⟨Elkies28.K28Q009.datum327.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137222 : Fin 149155) 241207
    Elkies28.K28Q009.datum327.translatedRoot Elkies28.K28Q009.datum328.translatedRoot Elkies28.K28Q009.datum329.translatedRoot
    Elkies28.K28Q009.datum327.exponent Elkies28.K28Q009.datum328.exponent Elkies28.K28Q009.datum329.exponent
    Elkies28.K28Q009.datum327.root Elkies28.K28Q009.datum328.root Elkies28.K28Q009.datum329.root
    21344 21345 21346
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum327 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum327 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum327 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21344, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum328 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum328 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum328 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum329 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum329 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum329 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21346, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137222) =
      [(21344, 2), (21345, 2), (21346, 2)])

/-- Fully split scalar CSR row 137223, above 241327. -/
theorem row_137223 : ordinaryPi (FullData.A.row (137223 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 241327) := ⟨Elkies28.K28Q009.datum333.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137223 : Fin 149155) 241327
    Elkies28.K28Q009.datum333.translatedRoot Elkies28.K28Q009.datum334.translatedRoot Elkies28.K28Q009.datum335.translatedRoot
    Elkies28.K28Q009.datum333.exponent Elkies28.K28Q009.datum334.exponent Elkies28.K28Q009.datum335.exponent
    Elkies28.K28Q009.datum333.root Elkies28.K28Q009.datum334.root Elkies28.K28Q009.datum335.root
    21350 21351 21352
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum333 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum333 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum333 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum334 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum334 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum334 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum335 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum335 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum335 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21352, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137223) =
      [(21350, 2), (21351, 2), (21352, 2)])

/-- Fully split scalar CSR row 137224, above 241429. -/
theorem row_137224 : ordinaryPi (FullData.A.row (137224 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 241429) := ⟨Elkies28.K28Q009.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137224 : Fin 149155) 241429
    Elkies28.K28Q009.datum340.translatedRoot Elkies28.K28Q009.datum341.translatedRoot Elkies28.K28Q009.datum342.translatedRoot
    Elkies28.K28Q009.datum340.exponent Elkies28.K28Q009.datum341.exponent Elkies28.K28Q009.datum342.exponent
    Elkies28.K28Q009.datum340.root Elkies28.K28Q009.datum341.root Elkies28.K28Q009.datum342.root
    21357 21358 21359
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum340 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum340 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum340 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum341 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum341 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum341 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum342 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum342 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum342 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21359, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137224) =
      [(21357, 2), (21358, 2), (21359, 2)])

/-- Fully split scalar CSR row 137225, above 241537. -/
theorem row_137225 : ordinaryPi (FullData.A.row (137225 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 241537) := ⟨Elkies28.K28Q009.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137225 : Fin 149155) 241537
    Elkies28.K28Q009.datum348.translatedRoot Elkies28.K28Q009.datum349.translatedRoot Elkies28.K28Q009.datum350.translatedRoot
    Elkies28.K28Q009.datum348.exponent Elkies28.K28Q009.datum349.exponent Elkies28.K28Q009.datum350.exponent
    Elkies28.K28Q009.datum348.root Elkies28.K28Q009.datum349.root Elkies28.K28Q009.datum350.root
    21365 21366 21367
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum348 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum348 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum348 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum349 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum349 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum349 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21366, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum350 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum350 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum350 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21367, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137225) =
      [(21365, 2), (21366, 2), (21367, 2)])

/-- Fully split scalar CSR row 137226, above 241559. -/
theorem row_137226 : ordinaryPi (FullData.A.row (137226 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 241559) := ⟨Elkies28.K28Q009.datum352.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137226 : Fin 149155) 241559
    Elkies28.K28Q009.datum352.translatedRoot Elkies28.K28Q009.datum353.translatedRoot Elkies28.K28Q009.datum354.translatedRoot
    Elkies28.K28Q009.datum352.exponent Elkies28.K28Q009.datum353.exponent Elkies28.K28Q009.datum354.exponent
    Elkies28.K28Q009.datum352.root Elkies28.K28Q009.datum353.root Elkies28.K28Q009.datum354.root
    21369 21370 21371
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum352 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum352 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum352 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum353 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum353 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum353 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum354 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum354 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum354 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21371, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137226) =
      [(21369, 2), (21370, 2), (21371, 2)])

/-- Fully split scalar CSR row 137227, above 241589. -/
theorem row_137227 : ordinaryPi (FullData.A.row (137227 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 241589) := ⟨Elkies28.K28Q009.datum357.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137227 : Fin 149155) 241589
    Elkies28.K28Q009.datum357.translatedRoot Elkies28.K28Q009.datum358.translatedRoot Elkies28.K28Q009.datum359.translatedRoot
    Elkies28.K28Q009.datum357.exponent Elkies28.K28Q009.datum358.exponent Elkies28.K28Q009.datum359.exponent
    Elkies28.K28Q009.datum357.root Elkies28.K28Q009.datum358.root Elkies28.K28Q009.datum359.root
    21374 21375 21376
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum357 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum357 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum357 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum358 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum358 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum358 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum359 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum359 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum359 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21376, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137227) =
      [(21374, 2), (21375, 2), (21376, 2)])

/-- Fully split scalar CSR row 137228, above 241679. -/
theorem row_137228 : ordinaryPi (FullData.A.row (137228 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 241679) := ⟨Elkies28.K28Q009.datum363.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137228 : Fin 149155) 241679
    Elkies28.K28Q009.datum363.translatedRoot Elkies28.K28Q009.datum364.translatedRoot Elkies28.K28Q009.datum365.translatedRoot
    Elkies28.K28Q009.datum363.exponent Elkies28.K28Q009.datum364.exponent Elkies28.K28Q009.datum365.exponent
    Elkies28.K28Q009.datum363.root Elkies28.K28Q009.datum364.root Elkies28.K28Q009.datum365.root
    21380 21381 21382
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum363 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum363 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum363 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum364 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum364 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum364 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum365 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum365 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum365 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21382, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137228) =
      [(21380, 2), (21381, 2), (21382, 2)])

/-- Fully split scalar CSR row 137229, above 241823. -/
theorem row_137229 : ordinaryPi (FullData.A.row (137229 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 241823) := ⟨Elkies28.K28Q009.datum375.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137229 : Fin 149155) 241823
    Elkies28.K28Q009.datum375.translatedRoot Elkies28.K28Q009.datum376.translatedRoot Elkies28.K28Q009.datum377.translatedRoot
    Elkies28.K28Q009.datum375.exponent Elkies28.K28Q009.datum376.exponent Elkies28.K28Q009.datum377.exponent
    Elkies28.K28Q009.datum375.root Elkies28.K28Q009.datum376.root Elkies28.K28Q009.datum377.root
    21392 21393 21394
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum375 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum375 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum375 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum376 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum376 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum376 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum377 ∈ Elkies28.K28C106.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum377 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum377 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21394, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137229) =
      [(21392, 2), (21393, 2), (21394, 2)])

/-- Fully split scalar CSR row 137230, above 241931. -/
theorem row_137230 : ordinaryPi (FullData.A.row (137230 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 241931) := ⟨Elkies28.K28Q009.datum384.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137230 : Fin 149155) 241931
    Elkies28.K28Q009.datum384.translatedRoot Elkies28.K28Q009.datum385.translatedRoot Elkies28.K28Q009.datum386.translatedRoot
    Elkies28.K28Q009.datum384.exponent Elkies28.K28Q009.datum385.exponent Elkies28.K28Q009.datum386.exponent
    Elkies28.K28Q009.datum384.root Elkies28.K28Q009.datum385.root Elkies28.K28Q009.datum386.root
    21401 21402 21403
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum384 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum384 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum384 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum385 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum385 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum385 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum386 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum386 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum386 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21403, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137230) =
      [(21401, 2), (21402, 2), (21403, 2)])

/-- Fully split scalar CSR row 137231, above 241939. -/
theorem row_137231 : ordinaryPi (FullData.A.row (137231 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 241939) := ⟨Elkies28.K28Q009.datum387.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137231 : Fin 149155) 241939
    Elkies28.K28Q009.datum387.translatedRoot Elkies28.K28Q009.datum388.translatedRoot Elkies28.K28Q009.datum389.translatedRoot
    Elkies28.K28Q009.datum387.exponent Elkies28.K28Q009.datum388.exponent Elkies28.K28Q009.datum389.exponent
    Elkies28.K28Q009.datum387.root Elkies28.K28Q009.datum388.root Elkies28.K28Q009.datum389.root
    21404 21405 21406
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum387 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum387 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum387 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum388 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum388 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum388 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum389 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum389 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum389 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21406, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137231) =
      [(21404, 2), (21405, 2), (21406, 2)])

/-- Fully split scalar CSR row 137232, above 241963. -/
theorem row_137232 : ordinaryPi (FullData.A.row (137232 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 241963) := ⟨Elkies28.K28Q009.datum391.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137232 : Fin 149155) 241963
    Elkies28.K28Q009.datum391.translatedRoot Elkies28.K28Q009.datum392.translatedRoot Elkies28.K28Q009.datum393.translatedRoot
    Elkies28.K28Q009.datum391.exponent Elkies28.K28Q009.datum392.exponent Elkies28.K28Q009.datum393.exponent
    Elkies28.K28Q009.datum391.root Elkies28.K28Q009.datum392.root Elkies28.K28Q009.datum393.root
    21408 21409 21410
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum391 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum391 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum391 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum392 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum392 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum392 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum393 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum393 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum393 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21410, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137232) =
      [(21408, 2), (21409, 2), (21410, 2)])

/-- Fully split scalar CSR row 137233, above 241979. -/
theorem row_137233 : ordinaryPi (FullData.A.row (137233 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 241979) := ⟨Elkies28.K28Q009.datum394.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137233 : Fin 149155) 241979
    Elkies28.K28Q009.datum394.translatedRoot Elkies28.K28Q009.datum395.translatedRoot Elkies28.K28Q009.datum396.translatedRoot
    Elkies28.K28Q009.datum394.exponent Elkies28.K28Q009.datum395.exponent Elkies28.K28Q009.datum396.exponent
    Elkies28.K28Q009.datum394.root Elkies28.K28Q009.datum395.root Elkies28.K28Q009.datum396.root
    21411 21412 21413
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum394 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum394 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum394 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum395 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum395 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum395 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21412, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum396 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum396 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum396 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21413, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137233) =
      [(21411, 2), (21412, 2), (21413, 2)])

/-- Fully split scalar CSR row 137234, above 242083. -/
theorem row_137234 : ordinaryPi (FullData.A.row (137234 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 242083) := ⟨Elkies28.K28Q009.datum399.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137234 : Fin 149155) 242083
    Elkies28.K28Q009.datum399.translatedRoot Elkies28.K28Q010.datum000.translatedRoot Elkies28.K28Q010.datum001.translatedRoot
    Elkies28.K28Q009.datum399.exponent Elkies28.K28Q010.datum000.exponent Elkies28.K28Q010.datum001.exponent
    Elkies28.K28Q009.datum399.root Elkies28.K28Q010.datum000.root Elkies28.K28Q010.datum001.root
    21416 21417 21418
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum399 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum399 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum399 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q009.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum000 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum000 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum000 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum001 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum001 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum001 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21418, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137234) =
      [(21416, 2), (21417, 2), (21418, 2)])

/-- Fully split scalar CSR row 137235, above 242161. -/
theorem row_137235 : ordinaryPi (FullData.A.row (137235 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 242161) := ⟨Elkies28.K28Q010.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137235 : Fin 149155) 242161
    Elkies28.K28Q010.datum006.translatedRoot Elkies28.K28Q010.datum007.translatedRoot Elkies28.K28Q010.datum008.translatedRoot
    Elkies28.K28Q010.datum006.exponent Elkies28.K28Q010.datum007.exponent Elkies28.K28Q010.datum008.exponent
    Elkies28.K28Q010.datum006.root Elkies28.K28Q010.datum007.root Elkies28.K28Q010.datum008.root
    21423 21424 21425
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum006 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum006 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum006 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum007 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum007 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum007 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum008 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum008 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum008 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21425, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137235) =
      [(21423, 2), (21424, 2), (21425, 2)])

/-- Fully split scalar CSR row 137236, above 242171. -/
theorem row_137236 : ordinaryPi (FullData.A.row (137236 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 242171) := ⟨Elkies28.K28Q010.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137236 : Fin 149155) 242171
    Elkies28.K28Q010.datum009.translatedRoot Elkies28.K28Q010.datum010.translatedRoot Elkies28.K28Q010.datum011.translatedRoot
    Elkies28.K28Q010.datum009.exponent Elkies28.K28Q010.datum010.exponent Elkies28.K28Q010.datum011.exponent
    Elkies28.K28Q010.datum009.root Elkies28.K28Q010.datum010.root Elkies28.K28Q010.datum011.root
    21426 21427 21428
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum009 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum009 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum009 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum010 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum010 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum010 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum011 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum011 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum011 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21428, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137236) =
      [(21426, 2), (21427, 2), (21428, 2)])

/-- Fully split scalar CSR row 137237, above 242201. -/
theorem row_137237 : ordinaryPi (FullData.A.row (137237 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 242201) := ⟨Elkies28.K28Q010.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137237 : Fin 149155) 242201
    Elkies28.K28Q010.datum014.translatedRoot Elkies28.K28Q010.datum015.translatedRoot Elkies28.K28Q010.datum016.translatedRoot
    Elkies28.K28Q010.datum014.exponent Elkies28.K28Q010.datum015.exponent Elkies28.K28Q010.datum016.exponent
    Elkies28.K28Q010.datum014.root Elkies28.K28Q010.datum015.root Elkies28.K28Q010.datum016.root
    21431 21432 21433
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum014 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum014 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum014 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum015 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum015 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum015 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum016 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum016 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum016 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21433, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137237) =
      [(21431, 2), (21432, 2), (21433, 2)])

/-- Fully split scalar CSR row 137238, above 242467. -/
theorem row_137238 : ordinaryPi (FullData.A.row (137238 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 242467) := ⟨Elkies28.K28Q010.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137238 : Fin 149155) 242467
    Elkies28.K28Q010.datum032.translatedRoot Elkies28.K28Q010.datum033.translatedRoot Elkies28.K28Q010.datum034.translatedRoot
    Elkies28.K28Q010.datum032.exponent Elkies28.K28Q010.datum033.exponent Elkies28.K28Q010.datum034.exponent
    Elkies28.K28Q010.datum032.root Elkies28.K28Q010.datum033.root Elkies28.K28Q010.datum034.root
    21449 21450 21451
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum032 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum032 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum033 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum033 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum033 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum034 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum034 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum034 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21451, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137238) =
      [(21449, 2), (21450, 2), (21451, 2)])

/-- Fully split scalar CSR row 137239, above 242491. -/
theorem row_137239 : ordinaryPi (FullData.A.row (137239 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 242491) := ⟨Elkies28.K28Q010.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137239 : Fin 149155) 242491
    Elkies28.K28Q010.datum035.translatedRoot Elkies28.K28Q010.datum036.translatedRoot Elkies28.K28Q010.datum037.translatedRoot
    Elkies28.K28Q010.datum035.exponent Elkies28.K28Q010.datum036.exponent Elkies28.K28Q010.datum037.exponent
    Elkies28.K28Q010.datum035.root Elkies28.K28Q010.datum036.root Elkies28.K28Q010.datum037.root
    21452 21453 21454
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum035 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum035 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum035 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum036 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum036 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum036 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum037 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum037 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum037 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21454, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137239) =
      [(21452, 2), (21453, 2), (21454, 2)])

/-- Fully split scalar CSR row 137240, above 242551. -/
theorem row_137240 : ordinaryPi (FullData.A.row (137240 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 242551) := ⟨Elkies28.K28Q010.datum040.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137240 : Fin 149155) 242551
    Elkies28.K28Q010.datum040.translatedRoot Elkies28.K28Q010.datum041.translatedRoot Elkies28.K28Q010.datum042.translatedRoot
    Elkies28.K28Q010.datum040.exponent Elkies28.K28Q010.datum041.exponent Elkies28.K28Q010.datum042.exponent
    Elkies28.K28Q010.datum040.root Elkies28.K28Q010.datum041.root Elkies28.K28Q010.datum042.root
    21457 21458 21459
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum040 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum040 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum040 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum041 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum041 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum041 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum042 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum042 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum042 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21459, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137240) =
      [(21457, 2), (21458, 2), (21459, 2)])

/-- Fully split scalar CSR row 137241, above 242647. -/
theorem row_137241 : ordinaryPi (FullData.A.row (137241 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 242647) := ⟨Elkies28.K28Q010.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137241 : Fin 149155) 242647
    Elkies28.K28Q010.datum048.translatedRoot Elkies28.K28Q010.datum049.translatedRoot Elkies28.K28Q010.datum050.translatedRoot
    Elkies28.K28Q010.datum048.exponent Elkies28.K28Q010.datum049.exponent Elkies28.K28Q010.datum050.exponent
    Elkies28.K28Q010.datum048.root Elkies28.K28Q010.datum049.root Elkies28.K28Q010.datum050.root
    21465 21466 21467
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum048 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum048 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum048 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum049 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum049 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum049 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum050 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum050 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum050 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21467, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137241) =
      [(21465, 2), (21466, 2), (21467, 2)])

/-- Fully split scalar CSR row 137242, above 242729. -/
theorem row_137242 : ordinaryPi (FullData.A.row (137242 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 242729) := ⟨Elkies28.K28Q010.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137242 : Fin 149155) 242729
    Elkies28.K28Q010.datum053.translatedRoot Elkies28.K28Q010.datum054.translatedRoot Elkies28.K28Q010.datum055.translatedRoot
    Elkies28.K28Q010.datum053.exponent Elkies28.K28Q010.datum054.exponent Elkies28.K28Q010.datum055.exponent
    Elkies28.K28Q010.datum053.root Elkies28.K28Q010.datum054.root Elkies28.K28Q010.datum055.root
    21470 21471 21472
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum053 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum053 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum053 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21470, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum054 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum054 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum054 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum055 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum055 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum055 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21472, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137242) =
      [(21470, 2), (21471, 2), (21472, 2)])

/-- Fully split scalar CSR row 137243, above 242773. -/
theorem row_137243 : ordinaryPi (FullData.A.row (137243 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 242773) := ⟨Elkies28.K28Q010.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137243 : Fin 149155) 242773
    Elkies28.K28Q010.datum057.translatedRoot Elkies28.K28Q010.datum058.translatedRoot Elkies28.K28Q010.datum059.translatedRoot
    Elkies28.K28Q010.datum057.exponent Elkies28.K28Q010.datum058.exponent Elkies28.K28Q010.datum059.exponent
    Elkies28.K28Q010.datum057.root Elkies28.K28Q010.datum058.root Elkies28.K28Q010.datum059.root
    21474 21475 21476
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum057 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum057 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum057 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum058 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum058 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum058 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum059 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum059 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum059 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21476, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137243) =
      [(21474, 2), (21475, 2), (21476, 2)])

/-- Fully split scalar CSR row 137244, above 242911. -/
theorem row_137244 : ordinaryPi (FullData.A.row (137244 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 242911) := ⟨Elkies28.K28Q010.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137244 : Fin 149155) 242911
    Elkies28.K28Q010.datum066.translatedRoot Elkies28.K28Q010.datum067.translatedRoot Elkies28.K28Q010.datum068.translatedRoot
    Elkies28.K28Q010.datum066.exponent Elkies28.K28Q010.datum067.exponent Elkies28.K28Q010.datum068.exponent
    Elkies28.K28Q010.datum066.root Elkies28.K28Q010.datum067.root Elkies28.K28Q010.datum068.root
    21483 21484 21485
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum066 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum066 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum066 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum067 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum067 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum067 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum068 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum068 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum068 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21485, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137244) =
      [(21483, 2), (21484, 2), (21485, 2)])

/-- Fully split scalar CSR row 137245, above 242923. -/
theorem row_137245 : ordinaryPi (FullData.A.row (137245 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 242923) := ⟨Elkies28.K28Q010.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137245 : Fin 149155) 242923
    Elkies28.K28Q010.datum069.translatedRoot Elkies28.K28Q010.datum070.translatedRoot Elkies28.K28Q010.datum071.translatedRoot
    Elkies28.K28Q010.datum069.exponent Elkies28.K28Q010.datum070.exponent Elkies28.K28Q010.datum071.exponent
    Elkies28.K28Q010.datum069.root Elkies28.K28Q010.datum070.root Elkies28.K28Q010.datum071.root
    21486 21487 21488
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum069 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum069 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum069 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum070 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum070 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum070 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum071 ∈ Elkies28.K28C107.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum071 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum071 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q010.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨21488, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137245) =
      [(21486, 2), (21487, 2), (21488, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
