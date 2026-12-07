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
/-- Fully split scalar CSR row 136246, above 169891. -/
theorem row_136246 : ordinaryPi (FullData.A.row (136246 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 169891) := ⟨Elkies28.K28R077.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136246 : Fin 149155) 169891
    Elkies28.K28R077.datum158.translatedRoot Elkies28.K28R077.datum159.translatedRoot Elkies28.K28R077.datum160.translatedRoot
    Elkies28.K28R077.datum158.exponent Elkies28.K28R077.datum159.exponent Elkies28.K28R077.datum160.exponent
    Elkies28.K28R077.datum158.root Elkies28.K28R077.datum159.root Elkies28.K28R077.datum160.root
    15575 15576 15577
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum158 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum158 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum158 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum159 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum159 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum159 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum160 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum160 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum160 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15577, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136246) =
      [(15575, 2), (15576, 2), (15577, 2)])

/-- Fully split scalar CSR row 136247, above 169913. -/
theorem row_136247 : ordinaryPi (FullData.A.row (136247 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 169913) := ⟨Elkies28.K28R077.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136247 : Fin 149155) 169913
    Elkies28.K28R077.datum161.translatedRoot Elkies28.K28R077.datum162.translatedRoot Elkies28.K28R077.datum163.translatedRoot
    Elkies28.K28R077.datum161.exponent Elkies28.K28R077.datum162.exponent Elkies28.K28R077.datum163.exponent
    Elkies28.K28R077.datum161.root Elkies28.K28R077.datum162.root Elkies28.K28R077.datum163.root
    15578 15579 15580
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum161 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum161 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum161 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum162 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum162 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum162 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum163 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum163 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum163 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15580, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136247) =
      [(15578, 2), (15579, 2), (15580, 2)])

/-- Fully split scalar CSR row 136248, above 169919. -/
theorem row_136248 : ordinaryPi (FullData.A.row (136248 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 169919) := ⟨Elkies28.K28R077.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136248 : Fin 149155) 169919
    Elkies28.K28R077.datum164.translatedRoot Elkies28.K28R077.datum165.translatedRoot Elkies28.K28R077.datum166.translatedRoot
    Elkies28.K28R077.datum164.exponent Elkies28.K28R077.datum165.exponent Elkies28.K28R077.datum166.exponent
    Elkies28.K28R077.datum164.root Elkies28.K28R077.datum165.root Elkies28.K28R077.datum166.root
    15581 15582 15583
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum164 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum164 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum164 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum165 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum165 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum165 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum166 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum166 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum166 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15583, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136248) =
      [(15581, 2), (15582, 2), (15583, 2)])

/-- Fully split scalar CSR row 136249, above 169951. -/
theorem row_136249 : ordinaryPi (FullData.A.row (136249 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 169951) := ⟨Elkies28.K28R077.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136249 : Fin 149155) 169951
    Elkies28.K28R077.datum170.translatedRoot Elkies28.K28R077.datum171.translatedRoot Elkies28.K28R077.datum172.translatedRoot
    Elkies28.K28R077.datum170.exponent Elkies28.K28R077.datum171.exponent Elkies28.K28R077.datum172.exponent
    Elkies28.K28R077.datum170.root Elkies28.K28R077.datum171.root Elkies28.K28R077.datum172.root
    15587 15588 15589
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum170 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum170 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum170 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15587, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum171 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum171 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum171 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15588, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum172 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum172 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum172 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15589, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136249) =
      [(15587, 2), (15588, 2), (15589, 2)])

/-- Fully split scalar CSR row 136250, above 169957. -/
theorem row_136250 : ordinaryPi (FullData.A.row (136250 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 169957) := ⟨Elkies28.K28R077.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136250 : Fin 149155) 169957
    Elkies28.K28R077.datum173.translatedRoot Elkies28.K28R077.datum174.translatedRoot Elkies28.K28R077.datum175.translatedRoot
    Elkies28.K28R077.datum173.exponent Elkies28.K28R077.datum174.exponent Elkies28.K28R077.datum175.exponent
    Elkies28.K28R077.datum173.root Elkies28.K28R077.datum174.root Elkies28.K28R077.datum175.root
    15590 15591 15592
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum173 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum173 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum173 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum174 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum174 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum174 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum175 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum175 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum175 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15592, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136250) =
      [(15590, 2), (15591, 2), (15592, 2)])

/-- Fully split scalar CSR row 136251, above 170047. -/
theorem row_136251 : ordinaryPi (FullData.A.row (136251 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 170047) := ⟨Elkies28.K28R077.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136251 : Fin 149155) 170047
    Elkies28.K28R077.datum179.translatedRoot Elkies28.K28R077.datum180.translatedRoot Elkies28.K28R077.datum181.translatedRoot
    Elkies28.K28R077.datum179.exponent Elkies28.K28R077.datum180.exponent Elkies28.K28R077.datum181.exponent
    Elkies28.K28R077.datum179.root Elkies28.K28R077.datum180.root Elkies28.K28R077.datum181.root
    15596 15597 15598
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum179 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum179 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum179 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum180 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum180 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum180 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum181 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum181 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum181 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15598, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136251) =
      [(15596, 2), (15597, 2), (15598, 2)])

/-- Fully split scalar CSR row 136252, above 170063. -/
theorem row_136252 : ordinaryPi (FullData.A.row (136252 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 170063) := ⟨Elkies28.K28R077.datum183.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136252 : Fin 149155) 170063
    Elkies28.K28R077.datum183.translatedRoot Elkies28.K28R077.datum184.translatedRoot Elkies28.K28R077.datum185.translatedRoot
    Elkies28.K28R077.datum183.exponent Elkies28.K28R077.datum184.exponent Elkies28.K28R077.datum185.exponent
    Elkies28.K28R077.datum183.root Elkies28.K28R077.datum184.root Elkies28.K28R077.datum185.root
    15600 15601 15602
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum183 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum183 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum183 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15600, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum184 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum184 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum184 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum185 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum185 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum185 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15602, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136252) =
      [(15600, 2), (15601, 2), (15602, 2)])

/-- Fully split scalar CSR row 136253, above 170099. -/
theorem row_136253 : ordinaryPi (FullData.A.row (136253 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 170099) := ⟨Elkies28.K28R077.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136253 : Fin 149155) 170099
    Elkies28.K28R077.datum187.translatedRoot Elkies28.K28R077.datum188.translatedRoot Elkies28.K28R077.datum189.translatedRoot
    Elkies28.K28R077.datum187.exponent Elkies28.K28R077.datum188.exponent Elkies28.K28R077.datum189.exponent
    Elkies28.K28R077.datum187.root Elkies28.K28R077.datum188.root Elkies28.K28R077.datum189.root
    15604 15605 15606
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum187 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum187 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum187 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum188 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum188 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum188 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum189 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum189 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum189 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15606, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136253) =
      [(15604, 2), (15605, 2), (15606, 2)])

/-- Fully split scalar CSR row 136254, above 170123. -/
theorem row_136254 : ordinaryPi (FullData.A.row (136254 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 170123) := ⟨Elkies28.K28R077.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136254 : Fin 149155) 170123
    Elkies28.K28R077.datum191.translatedRoot Elkies28.K28R077.datum192.translatedRoot Elkies28.K28R077.datum193.translatedRoot
    Elkies28.K28R077.datum191.exponent Elkies28.K28R077.datum192.exponent Elkies28.K28R077.datum193.exponent
    Elkies28.K28R077.datum191.root Elkies28.K28R077.datum192.root Elkies28.K28R077.datum193.root
    15608 15609 15610
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum191 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum191 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum191 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum192 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum192 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum192 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum193 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum193 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum193 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15610, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136254) =
      [(15608, 2), (15609, 2), (15610, 2)])

/-- Fully split scalar CSR row 136255, above 170249. -/
theorem row_136255 : ordinaryPi (FullData.A.row (136255 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 170249) := ⟨Elkies28.K28R077.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136255 : Fin 149155) 170249
    Elkies28.K28R077.datum198.translatedRoot Elkies28.K28R077.datum199.translatedRoot Elkies28.K28R078.datum000.translatedRoot
    Elkies28.K28R077.datum198.exponent Elkies28.K28R077.datum199.exponent Elkies28.K28R078.datum000.exponent
    Elkies28.K28R077.datum198.root Elkies28.K28R077.datum199.root Elkies28.K28R078.datum000.root
    15615 15616 15617
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum198 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum198 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum198 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum199 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum199 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum199 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum000 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum000 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum000 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15617, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136255) =
      [(15615, 2), (15616, 2), (15617, 2)])

/-- Fully split scalar CSR row 136256, above 170347. -/
theorem row_136256 : ordinaryPi (FullData.A.row (136256 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 170347) := ⟨Elkies28.K28R078.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136256 : Fin 149155) 170347
    Elkies28.K28R078.datum007.translatedRoot Elkies28.K28R078.datum008.translatedRoot Elkies28.K28R078.datum009.translatedRoot
    Elkies28.K28R078.datum007.exponent Elkies28.K28R078.datum008.exponent Elkies28.K28R078.datum009.exponent
    Elkies28.K28R078.datum007.root Elkies28.K28R078.datum008.root Elkies28.K28R078.datum009.root
    15624 15625 15626
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum007 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum007 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum007 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum008 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum008 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum008 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum009 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum009 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum009 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15626, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136256) =
      [(15624, 2), (15625, 2), (15626, 2)])

/-- Fully split scalar CSR row 136257, above 170369. -/
theorem row_136257 : ordinaryPi (FullData.A.row (136257 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 170369) := ⟨Elkies28.K28R078.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136257 : Fin 149155) 170369
    Elkies28.K28R078.datum012.translatedRoot Elkies28.K28R078.datum013.translatedRoot Elkies28.K28R078.datum014.translatedRoot
    Elkies28.K28R078.datum012.exponent Elkies28.K28R078.datum013.exponent Elkies28.K28R078.datum014.exponent
    Elkies28.K28R078.datum012.root Elkies28.K28R078.datum013.root Elkies28.K28R078.datum014.root
    15629 15630 15631
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum012 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum012 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum012 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum013 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum013 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum013 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum014 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum014 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum014 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15631, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136257) =
      [(15629, 2), (15630, 2), (15631, 2)])

/-- Fully split scalar CSR row 136258, above 170371. -/
theorem row_136258 : ordinaryPi (FullData.A.row (136258 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 170371) := ⟨Elkies28.K28R078.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136258 : Fin 149155) 170371
    Elkies28.K28R078.datum015.translatedRoot Elkies28.K28R078.datum016.translatedRoot Elkies28.K28R078.datum017.translatedRoot
    Elkies28.K28R078.datum015.exponent Elkies28.K28R078.datum016.exponent Elkies28.K28R078.datum017.exponent
    Elkies28.K28R078.datum015.root Elkies28.K28R078.datum016.root Elkies28.K28R078.datum017.root
    15632 15633 15634
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum015 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum015 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum015 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15632, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum016 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum016 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum016 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum017 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum017 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum017 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15634, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136258) =
      [(15632, 2), (15633, 2), (15634, 2)])

/-- Fully split scalar CSR row 136259, above 170413. -/
theorem row_136259 : ordinaryPi (FullData.A.row (136259 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 170413) := ⟨Elkies28.K28R078.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136259 : Fin 149155) 170413
    Elkies28.K28R078.datum019.translatedRoot Elkies28.K28R078.datum020.translatedRoot Elkies28.K28R078.datum021.translatedRoot
    Elkies28.K28R078.datum019.exponent Elkies28.K28R078.datum020.exponent Elkies28.K28R078.datum021.exponent
    Elkies28.K28R078.datum019.root Elkies28.K28R078.datum020.root Elkies28.K28R078.datum021.root
    15636 15637 15638
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum019 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum019 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum019 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum020 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum020 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum020 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15637, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum021 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum021 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum021 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15638, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136259) =
      [(15636, 2), (15637, 2), (15638, 2)])

/-- Fully split scalar CSR row 136260, above 170473. -/
theorem row_136260 : ordinaryPi (FullData.A.row (136260 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 170473) := ⟨Elkies28.K28R078.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136260 : Fin 149155) 170473
    Elkies28.K28R078.datum023.translatedRoot Elkies28.K28R078.datum024.translatedRoot Elkies28.K28R078.datum025.translatedRoot
    Elkies28.K28R078.datum023.exponent Elkies28.K28R078.datum024.exponent Elkies28.K28R078.datum025.exponent
    Elkies28.K28R078.datum023.root Elkies28.K28R078.datum024.root Elkies28.K28R078.datum025.root
    15640 15641 15642
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum023 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum023 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum023 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum024 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum024 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum024 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum025 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum025 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum025 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15642, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136260) =
      [(15640, 2), (15641, 2), (15642, 2)])

/-- Fully split scalar CSR row 136261, above 170503. -/
theorem row_136261 : ordinaryPi (FullData.A.row (136261 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 170503) := ⟨Elkies28.K28R078.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136261 : Fin 149155) 170503
    Elkies28.K28R078.datum028.translatedRoot Elkies28.K28R078.datum029.translatedRoot Elkies28.K28R078.datum030.translatedRoot
    Elkies28.K28R078.datum028.exponent Elkies28.K28R078.datum029.exponent Elkies28.K28R078.datum030.exponent
    Elkies28.K28R078.datum028.root Elkies28.K28R078.datum029.root Elkies28.K28R078.datum030.root
    15645 15646 15647
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum028 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum028 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum028 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum029 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum029 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum029 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum030 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum030 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum030 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15647, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136261) =
      [(15645, 2), (15646, 2), (15647, 2)])

/-- Fully split scalar CSR row 136262, above 170537. -/
theorem row_136262 : ordinaryPi (FullData.A.row (136262 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 170537) := ⟨Elkies28.K28R078.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136262 : Fin 149155) 170537
    Elkies28.K28R078.datum032.translatedRoot Elkies28.K28R078.datum033.translatedRoot Elkies28.K28R078.datum034.translatedRoot
    Elkies28.K28R078.datum032.exponent Elkies28.K28R078.datum033.exponent Elkies28.K28R078.datum034.exponent
    Elkies28.K28R078.datum032.root Elkies28.K28R078.datum033.root Elkies28.K28R078.datum034.root
    15649 15650 15651
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum032 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum032 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum033 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum033 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum033 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum034 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum034 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum034 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15651, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136262) =
      [(15649, 2), (15650, 2), (15651, 2)])

/-- Fully split scalar CSR row 136263, above 170539. -/
theorem row_136263 : ordinaryPi (FullData.A.row (136263 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 170539) := ⟨Elkies28.K28R078.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136263 : Fin 149155) 170539
    Elkies28.K28R078.datum035.translatedRoot Elkies28.K28R078.datum036.translatedRoot Elkies28.K28R078.datum037.translatedRoot
    Elkies28.K28R078.datum035.exponent Elkies28.K28R078.datum036.exponent Elkies28.K28R078.datum037.exponent
    Elkies28.K28R078.datum035.root Elkies28.K28R078.datum036.root Elkies28.K28R078.datum037.root
    15652 15653 15654
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum035 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum035 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum035 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15652, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum036 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum036 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum036 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum037 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum037 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum037 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15654, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136263) =
      [(15652, 2), (15653, 2), (15654, 2)])

/-- Fully split scalar CSR row 136264, above 170627. -/
theorem row_136264 : ordinaryPi (FullData.A.row (136264 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 170627) := ⟨Elkies28.K28R078.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136264 : Fin 149155) 170627
    Elkies28.K28R078.datum041.translatedRoot Elkies28.K28R078.datum042.translatedRoot Elkies28.K28R078.datum043.translatedRoot
    Elkies28.K28R078.datum041.exponent Elkies28.K28R078.datum042.exponent Elkies28.K28R078.datum043.exponent
    Elkies28.K28R078.datum041.root Elkies28.K28R078.datum042.root Elkies28.K28R078.datum043.root
    15658 15659 15660
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum041 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum041 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum041 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum042 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum042 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum042 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum043 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum043 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum043 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15660, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136264) =
      [(15658, 2), (15659, 2), (15660, 2)])

/-- Fully split scalar CSR row 136265, above 170669. -/
theorem row_136265 : ordinaryPi (FullData.A.row (136265 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 170669) := ⟨Elkies28.K28R078.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136265 : Fin 149155) 170669
    Elkies28.K28R078.datum046.translatedRoot Elkies28.K28R078.datum047.translatedRoot Elkies28.K28R078.datum048.translatedRoot
    Elkies28.K28R078.datum046.exponent Elkies28.K28R078.datum047.exponent Elkies28.K28R078.datum048.exponent
    Elkies28.K28R078.datum046.root Elkies28.K28R078.datum047.root Elkies28.K28R078.datum048.root
    15663 15664 15665
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum046 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum046 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum046 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum047 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum047 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum047 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum048 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum048 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum048 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15665, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136265) =
      [(15663, 2), (15664, 2), (15665, 2)])

/-- Fully split scalar CSR row 136266, above 170707. -/
theorem row_136266 : ordinaryPi (FullData.A.row (136266 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 170707) := ⟨Elkies28.K28R078.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136266 : Fin 149155) 170707
    Elkies28.K28R078.datum049.translatedRoot Elkies28.K28R078.datum050.translatedRoot Elkies28.K28R078.datum051.translatedRoot
    Elkies28.K28R078.datum049.exponent Elkies28.K28R078.datum050.exponent Elkies28.K28R078.datum051.exponent
    Elkies28.K28R078.datum049.root Elkies28.K28R078.datum050.root Elkies28.K28R078.datum051.root
    15666 15667 15668
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum049 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum049 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum049 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum050 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum050 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum050 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum051 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum051 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum051 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15668, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136266) =
      [(15666, 2), (15667, 2), (15668, 2)])

/-- Fully split scalar CSR row 136267, above 170749. -/
theorem row_136267 : ordinaryPi (FullData.A.row (136267 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 170749) := ⟨Elkies28.K28R078.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136267 : Fin 149155) 170749
    Elkies28.K28R078.datum053.translatedRoot Elkies28.K28R078.datum054.translatedRoot Elkies28.K28R078.datum055.translatedRoot
    Elkies28.K28R078.datum053.exponent Elkies28.K28R078.datum054.exponent Elkies28.K28R078.datum055.exponent
    Elkies28.K28R078.datum053.root Elkies28.K28R078.datum054.root Elkies28.K28R078.datum055.root
    15670 15671 15672
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum053 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum053 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum053 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum054 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum054 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum054 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum055 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum055 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum055 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15672, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136267) =
      [(15670, 2), (15671, 2), (15672, 2)])

/-- Fully split scalar CSR row 136268, above 171043. -/
theorem row_136268 : ordinaryPi (FullData.A.row (136268 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 171043) := ⟨Elkies28.K28R078.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136268 : Fin 149155) 171043
    Elkies28.K28R078.datum069.translatedRoot Elkies28.K28R078.datum070.translatedRoot Elkies28.K28R078.datum071.translatedRoot
    Elkies28.K28R078.datum069.exponent Elkies28.K28R078.datum070.exponent Elkies28.K28R078.datum071.exponent
    Elkies28.K28R078.datum069.root Elkies28.K28R078.datum070.root Elkies28.K28R078.datum071.root
    15686 15687 15688
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum069 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum069 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum069 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15686, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum070 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum070 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum070 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum071 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum071 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum071 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15688, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136268) =
      [(15686, 2), (15687, 2), (15688, 2)])

/-- Fully split scalar CSR row 136269, above 171167. -/
theorem row_136269 : ordinaryPi (FullData.A.row (136269 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 171167) := ⟨Elkies28.K28R078.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136269 : Fin 149155) 171167
    Elkies28.K28R078.datum078.translatedRoot Elkies28.K28R078.datum079.translatedRoot Elkies28.K28R078.datum080.translatedRoot
    Elkies28.K28R078.datum078.exponent Elkies28.K28R078.datum079.exponent Elkies28.K28R078.datum080.exponent
    Elkies28.K28R078.datum078.root Elkies28.K28R078.datum079.root Elkies28.K28R078.datum080.root
    15695 15696 15697
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum078 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum078 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum078 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum079 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum079 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum079 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum080 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum080 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum080 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15697, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136269) =
      [(15695, 2), (15696, 2), (15697, 2)])

/-- Fully split scalar CSR row 136270, above 171427. -/
theorem row_136270 : ordinaryPi (FullData.A.row (136270 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 171427) := ⟨Elkies28.K28R078.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136270 : Fin 149155) 171427
    Elkies28.K28R078.datum093.translatedRoot Elkies28.K28R078.datum094.translatedRoot Elkies28.K28R078.datum095.translatedRoot
    Elkies28.K28R078.datum093.exponent Elkies28.K28R078.datum094.exponent Elkies28.K28R078.datum095.exponent
    Elkies28.K28R078.datum093.root Elkies28.K28R078.datum094.root Elkies28.K28R078.datum095.root
    15710 15711 15712
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum093 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum093 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum093 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum094 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum094 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum094 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum095 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum095 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum095 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15712, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136270) =
      [(15710, 2), (15711, 2), (15712, 2)])

/-- Fully split scalar CSR row 136271, above 171529. -/
theorem row_136271 : ordinaryPi (FullData.A.row (136271 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 171529) := ⟨Elkies28.K28R078.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136271 : Fin 149155) 171529
    Elkies28.K28R078.datum101.translatedRoot Elkies28.K28R078.datum102.translatedRoot Elkies28.K28R078.datum103.translatedRoot
    Elkies28.K28R078.datum101.exponent Elkies28.K28R078.datum102.exponent Elkies28.K28R078.datum103.exponent
    Elkies28.K28R078.datum101.root Elkies28.K28R078.datum102.root Elkies28.K28R078.datum103.root
    15718 15719 15720
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum101 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum101 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum101 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum102 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum102 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum102 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum103 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum103 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum103 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15720, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136271) =
      [(15718, 2), (15719, 2), (15720, 2)])

/-- Fully split scalar CSR row 136272, above 171553. -/
theorem row_136272 : ordinaryPi (FullData.A.row (136272 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 171553) := ⟨Elkies28.K28R078.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136272 : Fin 149155) 171553
    Elkies28.K28R078.datum105.translatedRoot Elkies28.K28R078.datum106.translatedRoot Elkies28.K28R078.datum107.translatedRoot
    Elkies28.K28R078.datum105.exponent Elkies28.K28R078.datum106.exponent Elkies28.K28R078.datum107.exponent
    Elkies28.K28R078.datum105.root Elkies28.K28R078.datum106.root Elkies28.K28R078.datum107.root
    15722 15723 15724
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum105 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum105 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum105 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum106 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum106 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum106 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum107 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum107 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum107 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15724, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136272) =
      [(15722, 2), (15723, 2), (15724, 2)])

/-- Fully split scalar CSR row 136273, above 171571. -/
theorem row_136273 : ordinaryPi (FullData.A.row (136273 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 171571) := ⟨Elkies28.K28R078.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136273 : Fin 149155) 171571
    Elkies28.K28R078.datum108.translatedRoot Elkies28.K28R078.datum109.translatedRoot Elkies28.K28R078.datum110.translatedRoot
    Elkies28.K28R078.datum108.exponent Elkies28.K28R078.datum109.exponent Elkies28.K28R078.datum110.exponent
    Elkies28.K28R078.datum108.root Elkies28.K28R078.datum109.root Elkies28.K28R078.datum110.root
    15725 15726 15727
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum108 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum108 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum108 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum109 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum109 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum109 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum110 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum110 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum110 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15727, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136273) =
      [(15725, 2), (15726, 2), (15727, 2)])

/-- Fully split scalar CSR row 136274, above 171629. -/
theorem row_136274 : ordinaryPi (FullData.A.row (136274 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 171629) := ⟨Elkies28.K28R078.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136274 : Fin 149155) 171629
    Elkies28.K28R078.datum112.translatedRoot Elkies28.K28R078.datum113.translatedRoot Elkies28.K28R078.datum114.translatedRoot
    Elkies28.K28R078.datum112.exponent Elkies28.K28R078.datum113.exponent Elkies28.K28R078.datum114.exponent
    Elkies28.K28R078.datum112.root Elkies28.K28R078.datum113.root Elkies28.K28R078.datum114.root
    15729 15730 15731
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum112 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum112 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum112 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum113 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum113 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum113 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum114 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum114 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum114 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15731, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136274) =
      [(15729, 2), (15730, 2), (15731, 2)])

/-- Fully split scalar CSR row 136275, above 171719. -/
theorem row_136275 : ordinaryPi (FullData.A.row (136275 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 171719) := ⟨Elkies28.K28R078.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136275 : Fin 149155) 171719
    Elkies28.K28R078.datum119.translatedRoot Elkies28.K28R078.datum120.translatedRoot Elkies28.K28R078.datum121.translatedRoot
    Elkies28.K28R078.datum119.exponent Elkies28.K28R078.datum120.exponent Elkies28.K28R078.datum121.exponent
    Elkies28.K28R078.datum119.root Elkies28.K28R078.datum120.root Elkies28.K28R078.datum121.root
    15736 15737 15738
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum119 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum119 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum119 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum120 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum120 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum120 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum121 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum121 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum121 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15738, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136275) =
      [(15736, 2), (15737, 2), (15738, 2)])

/-- Fully split scalar CSR row 136276, above 171733. -/
theorem row_136276 : ordinaryPi (FullData.A.row (136276 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 171733) := ⟨Elkies28.K28R078.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136276 : Fin 149155) 171733
    Elkies28.K28R078.datum122.translatedRoot Elkies28.K28R078.datum123.translatedRoot Elkies28.K28R078.datum124.translatedRoot
    Elkies28.K28R078.datum122.exponent Elkies28.K28R078.datum123.exponent Elkies28.K28R078.datum124.exponent
    Elkies28.K28R078.datum122.root Elkies28.K28R078.datum123.root Elkies28.K28R078.datum124.root
    15739 15740 15741
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum122 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum122 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum122 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum123 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum123 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum123 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum124 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum124 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum124 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15741, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136276) =
      [(15739, 2), (15740, 2), (15741, 2)])

/-- Fully split scalar CSR row 136277, above 171881. -/
theorem row_136277 : ordinaryPi (FullData.A.row (136277 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 171881) := ⟨Elkies28.K28R078.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136277 : Fin 149155) 171881
    Elkies28.K28R078.datum133.translatedRoot Elkies28.K28R078.datum134.translatedRoot Elkies28.K28R078.datum135.translatedRoot
    Elkies28.K28R078.datum133.exponent Elkies28.K28R078.datum134.exponent Elkies28.K28R078.datum135.exponent
    Elkies28.K28R078.datum133.root Elkies28.K28R078.datum134.root Elkies28.K28R078.datum135.root
    15750 15751 15752
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum133 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum133 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum133 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15750, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum134 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum134 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum134 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum135 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum135 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum135 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15752, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136277) =
      [(15750, 2), (15751, 2), (15752, 2)])

/-- Fully split scalar CSR row 136278, above 172001. -/
theorem row_136278 : ordinaryPi (FullData.A.row (136278 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 172001) := ⟨Elkies28.K28R078.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136278 : Fin 149155) 172001
    Elkies28.K28R078.datum140.translatedRoot Elkies28.K28R078.datum141.translatedRoot Elkies28.K28R078.datum142.translatedRoot
    Elkies28.K28R078.datum140.exponent Elkies28.K28R078.datum141.exponent Elkies28.K28R078.datum142.exponent
    Elkies28.K28R078.datum140.root Elkies28.K28R078.datum141.root Elkies28.K28R078.datum142.root
    15757 15758 15759
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum140 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum140 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum140 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum141 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum141 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum141 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum142 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum142 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum142 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15759, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136278) =
      [(15757, 2), (15758, 2), (15759, 2)])

/-- Fully split scalar CSR row 136279, above 172009. -/
theorem row_136279 : ordinaryPi (FullData.A.row (136279 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 172009) := ⟨Elkies28.K28R078.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136279 : Fin 149155) 172009
    Elkies28.K28R078.datum143.translatedRoot Elkies28.K28R078.datum144.translatedRoot Elkies28.K28R078.datum145.translatedRoot
    Elkies28.K28R078.datum143.exponent Elkies28.K28R078.datum144.exponent Elkies28.K28R078.datum145.exponent
    Elkies28.K28R078.datum143.root Elkies28.K28R078.datum144.root Elkies28.K28R078.datum145.root
    15760 15761 15762
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum143 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum143 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum143 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum144 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum144 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum144 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum145 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum145 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum145 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15762, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136279) =
      [(15760, 2), (15761, 2), (15762, 2)])

/-- Fully split scalar CSR row 136280, above 172279. -/
theorem row_136280 : ordinaryPi (FullData.A.row (136280 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 172279) := ⟨Elkies28.K28R078.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136280 : Fin 149155) 172279
    Elkies28.K28R078.datum158.translatedRoot Elkies28.K28R078.datum159.translatedRoot Elkies28.K28R078.datum160.translatedRoot
    Elkies28.K28R078.datum158.exponent Elkies28.K28R078.datum159.exponent Elkies28.K28R078.datum160.exponent
    Elkies28.K28R078.datum158.root Elkies28.K28R078.datum159.root Elkies28.K28R078.datum160.root
    15775 15776 15777
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum158 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum158 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum158 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15775, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum159 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum159 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum159 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum160 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum160 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum160 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15777, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136280) =
      [(15775, 2), (15776, 2), (15777, 2)])

/-- Fully split scalar CSR row 136281, above 172307. -/
theorem row_136281 : ordinaryPi (FullData.A.row (136281 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 172307) := ⟨Elkies28.K28R078.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136281 : Fin 149155) 172307
    Elkies28.K28R078.datum161.translatedRoot Elkies28.K28R078.datum162.translatedRoot Elkies28.K28R078.datum163.translatedRoot
    Elkies28.K28R078.datum161.exponent Elkies28.K28R078.datum162.exponent Elkies28.K28R078.datum163.exponent
    Elkies28.K28R078.datum161.root Elkies28.K28R078.datum162.root Elkies28.K28R078.datum163.root
    15778 15779 15780
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum161 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum161 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum161 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum162 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum162 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum162 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum163 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum163 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum163 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15780, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136281) =
      [(15778, 2), (15779, 2), (15780, 2)])

/-- Fully split scalar CSR row 136282, above 172321. -/
theorem row_136282 : ordinaryPi (FullData.A.row (136282 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 172321) := ⟨Elkies28.K28R078.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136282 : Fin 149155) 172321
    Elkies28.K28R078.datum165.translatedRoot Elkies28.K28R078.datum166.translatedRoot Elkies28.K28R078.datum167.translatedRoot
    Elkies28.K28R078.datum165.exponent Elkies28.K28R078.datum166.exponent Elkies28.K28R078.datum167.exponent
    Elkies28.K28R078.datum165.root Elkies28.K28R078.datum166.root Elkies28.K28R078.datum167.root
    15782 15783 15784
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum165 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum165 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum165 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum166 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum166 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum166 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15783, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum167 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum167 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum167 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15784, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136282) =
      [(15782, 2), (15783, 2), (15784, 2)])

/-- Fully split scalar CSR row 136283, above 172331. -/
theorem row_136283 : ordinaryPi (FullData.A.row (136283 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 172331) := ⟨Elkies28.K28R078.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136283 : Fin 149155) 172331
    Elkies28.K28R078.datum168.translatedRoot Elkies28.K28R078.datum169.translatedRoot Elkies28.K28R078.datum170.translatedRoot
    Elkies28.K28R078.datum168.exponent Elkies28.K28R078.datum169.exponent Elkies28.K28R078.datum170.exponent
    Elkies28.K28R078.datum168.root Elkies28.K28R078.datum169.root Elkies28.K28R078.datum170.root
    15785 15786 15787
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum168 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum168 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum168 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum169 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum169 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum169 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum170 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum170 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum170 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15787, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136283) =
      [(15785, 2), (15786, 2), (15787, 2)])

/-- Fully split scalar CSR row 136284, above 172373. -/
theorem row_136284 : ordinaryPi (FullData.A.row (136284 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 172373) := ⟨Elkies28.K28R078.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136284 : Fin 149155) 172373
    Elkies28.K28R078.datum171.translatedRoot Elkies28.K28R078.datum172.translatedRoot Elkies28.K28R078.datum173.translatedRoot
    Elkies28.K28R078.datum171.exponent Elkies28.K28R078.datum172.exponent Elkies28.K28R078.datum173.exponent
    Elkies28.K28R078.datum171.root Elkies28.K28R078.datum172.root Elkies28.K28R078.datum173.root
    15788 15789 15790
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum171 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum171 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum171 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum172 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum172 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum172 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum173 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum173 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum173 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15790, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136284) =
      [(15788, 2), (15789, 2), (15790, 2)])

/-- Fully split scalar CSR row 136285, above 172411. -/
theorem row_136285 : ordinaryPi (FullData.A.row (136285 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 172411) := ⟨Elkies28.K28R078.datum175.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136285 : Fin 149155) 172411
    Elkies28.K28R078.datum175.translatedRoot Elkies28.K28R078.datum176.translatedRoot Elkies28.K28R078.datum177.translatedRoot
    Elkies28.K28R078.datum175.exponent Elkies28.K28R078.datum176.exponent Elkies28.K28R078.datum177.exponent
    Elkies28.K28R078.datum175.root Elkies28.K28R078.datum176.root Elkies28.K28R078.datum177.root
    15792 15793 15794
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum175 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum175 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum175 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum176 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum176 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum176 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum177 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum177 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum177 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15794, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136285) =
      [(15792, 2), (15793, 2), (15794, 2)])

/-- Fully split scalar CSR row 136286, above 172423. -/
theorem row_136286 : ordinaryPi (FullData.A.row (136286 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 172423) := ⟨Elkies28.K28R078.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136286 : Fin 149155) 172423
    Elkies28.K28R078.datum179.translatedRoot Elkies28.K28R078.datum180.translatedRoot Elkies28.K28R078.datum181.translatedRoot
    Elkies28.K28R078.datum179.exponent Elkies28.K28R078.datum180.exponent Elkies28.K28R078.datum181.exponent
    Elkies28.K28R078.datum179.root Elkies28.K28R078.datum180.root Elkies28.K28R078.datum181.root
    15796 15797 15798
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum179 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum179 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum179 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum180 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum180 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum180 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum181 ∈ Elkies28.K28C078.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum181 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum181 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15798, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136286) =
      [(15796, 2), (15797, 2), (15798, 2)])

/-- Fully split scalar CSR row 136287, above 172517. -/
theorem row_136287 : ordinaryPi (FullData.A.row (136287 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 172517) := ⟨Elkies28.K28R078.datum186.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136287 : Fin 149155) 172517
    Elkies28.K28R078.datum186.translatedRoot Elkies28.K28R078.datum187.translatedRoot Elkies28.K28R078.datum188.translatedRoot
    Elkies28.K28R078.datum186.exponent Elkies28.K28R078.datum187.exponent Elkies28.K28R078.datum188.exponent
    Elkies28.K28R078.datum186.root Elkies28.K28R078.datum187.root Elkies28.K28R078.datum188.root
    15803 15804 15805
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum186 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum186 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum186 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum187 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum187 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum187 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum188 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum188 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum188 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15805, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136287) =
      [(15803, 2), (15804, 2), (15805, 2)])

/-- Fully split scalar CSR row 136288, above 172589. -/
theorem row_136288 : ordinaryPi (FullData.A.row (136288 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 172589) := ⟨Elkies28.K28R078.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136288 : Fin 149155) 172589
    Elkies28.K28R078.datum194.translatedRoot Elkies28.K28R078.datum195.translatedRoot Elkies28.K28R078.datum196.translatedRoot
    Elkies28.K28R078.datum194.exponent Elkies28.K28R078.datum195.exponent Elkies28.K28R078.datum196.exponent
    Elkies28.K28R078.datum194.root Elkies28.K28R078.datum195.root Elkies28.K28R078.datum196.root
    15811 15812 15813
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum194 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum194 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum194 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum195 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum195 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum195 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15812, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum196 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum196 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum196 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15813, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136288) =
      [(15811, 2), (15812, 2), (15813, 2)])

/-- Fully split scalar CSR row 136289, above 172619. -/
theorem row_136289 : ordinaryPi (FullData.A.row (136289 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 172619) := ⟨Elkies28.K28R078.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136289 : Fin 149155) 172619
    Elkies28.K28R078.datum199.translatedRoot Elkies28.K28R079.datum000.translatedRoot Elkies28.K28R079.datum001.translatedRoot
    Elkies28.K28R078.datum199.exponent Elkies28.K28R079.datum000.exponent Elkies28.K28R079.datum001.exponent
    Elkies28.K28R078.datum199.root Elkies28.K28R079.datum000.root Elkies28.K28R079.datum001.root
    15816 15817 15818
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum199 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum199 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum199 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum000 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum000 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum000 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum001 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum001 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum001 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15818, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136289) =
      [(15816, 2), (15817, 2), (15818, 2)])

/-- Fully split scalar CSR row 136290, above 172717. -/
theorem row_136290 : ordinaryPi (FullData.A.row (136290 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 172717) := ⟨Elkies28.K28R079.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136290 : Fin 149155) 172717
    Elkies28.K28R079.datum009.translatedRoot Elkies28.K28R079.datum010.translatedRoot Elkies28.K28R079.datum011.translatedRoot
    Elkies28.K28R079.datum009.exponent Elkies28.K28R079.datum010.exponent Elkies28.K28R079.datum011.exponent
    Elkies28.K28R079.datum009.root Elkies28.K28R079.datum010.root Elkies28.K28R079.datum011.root
    15826 15827 15828
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum009 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum009 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum009 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum010 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum010 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum010 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum011 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum011 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum011 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15828, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136290) =
      [(15826, 2), (15827, 2), (15828, 2)])

/-- Fully split scalar CSR row 136291, above 172759. -/
theorem row_136291 : ordinaryPi (FullData.A.row (136291 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 172759) := ⟨Elkies28.K28R079.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136291 : Fin 149155) 172759
    Elkies28.K28R079.datum014.translatedRoot Elkies28.K28R079.datum015.translatedRoot Elkies28.K28R079.datum016.translatedRoot
    Elkies28.K28R079.datum014.exponent Elkies28.K28R079.datum015.exponent Elkies28.K28R079.datum016.exponent
    Elkies28.K28R079.datum014.root Elkies28.K28R079.datum015.root Elkies28.K28R079.datum016.root
    15831 15832 15833
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum014 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum014 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum014 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15831, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum015 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum015 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum015 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum016 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum016 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum016 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15833, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136291) =
      [(15831, 2), (15832, 2), (15833, 2)])

/-- Fully split scalar CSR row 136292, above 172787. -/
theorem row_136292 : ordinaryPi (FullData.A.row (136292 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 172787) := ⟨Elkies28.K28R079.datum017.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136292 : Fin 149155) 172787
    Elkies28.K28R079.datum017.translatedRoot Elkies28.K28R079.datum018.translatedRoot Elkies28.K28R079.datum019.translatedRoot
    Elkies28.K28R079.datum017.exponent Elkies28.K28R079.datum018.exponent Elkies28.K28R079.datum019.exponent
    Elkies28.K28R079.datum017.root Elkies28.K28R079.datum018.root Elkies28.K28R079.datum019.root
    15834 15835 15836
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum017 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum017 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum017 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum018 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum018 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum018 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum019 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum019 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum019 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15836, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136292) =
      [(15834, 2), (15835, 2), (15836, 2)])

/-- Fully split scalar CSR row 136293, above 172829. -/
theorem row_136293 : ordinaryPi (FullData.A.row (136293 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 172829) := ⟨Elkies28.K28R079.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136293 : Fin 149155) 172829
    Elkies28.K28R079.datum021.translatedRoot Elkies28.K28R079.datum022.translatedRoot Elkies28.K28R079.datum023.translatedRoot
    Elkies28.K28R079.datum021.exponent Elkies28.K28R079.datum022.exponent Elkies28.K28R079.datum023.exponent
    Elkies28.K28R079.datum021.root Elkies28.K28R079.datum022.root Elkies28.K28R079.datum023.root
    15838 15839 15840
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum021 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum021 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum021 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum022 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum022 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum022 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum023 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum023 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum023 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15840, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136293) =
      [(15838, 2), (15839, 2), (15840, 2)])

/-- Fully split scalar CSR row 136294, above 172969. -/
theorem row_136294 : ordinaryPi (FullData.A.row (136294 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 172969) := ⟨Elkies28.K28R079.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136294 : Fin 149155) 172969
    Elkies28.K28R079.datum031.translatedRoot Elkies28.K28R079.datum032.translatedRoot Elkies28.K28R079.datum033.translatedRoot
    Elkies28.K28R079.datum031.exponent Elkies28.K28R079.datum032.exponent Elkies28.K28R079.datum033.exponent
    Elkies28.K28R079.datum031.root Elkies28.K28R079.datum032.root Elkies28.K28R079.datum033.root
    15848 15849 15850
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum031 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum031 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum031 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum032 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum032 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum033 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum033 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum033 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15850, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136294) =
      [(15848, 2), (15849, 2), (15850, 2)])

/-- Fully split scalar CSR row 136295, above 172993. -/
theorem row_136295 : ordinaryPi (FullData.A.row (136295 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 172993) := ⟨Elkies28.K28R079.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136295 : Fin 149155) 172993
    Elkies28.K28R079.datum035.translatedRoot Elkies28.K28R079.datum036.translatedRoot Elkies28.K28R079.datum037.translatedRoot
    Elkies28.K28R079.datum035.exponent Elkies28.K28R079.datum036.exponent Elkies28.K28R079.datum037.exponent
    Elkies28.K28R079.datum035.root Elkies28.K28R079.datum036.root Elkies28.K28R079.datum037.root
    15852 15853 15854
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum035 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum035 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum035 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum036 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum036 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum036 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum037 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum037 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum037 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15854, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136295) =
      [(15852, 2), (15853, 2), (15854, 2)])

/-- Fully split scalar CSR row 136296, above 173023. -/
theorem row_136296 : ordinaryPi (FullData.A.row (136296 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 173023) := ⟨Elkies28.K28R079.datum040.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136296 : Fin 149155) 173023
    Elkies28.K28R079.datum040.translatedRoot Elkies28.K28R079.datum041.translatedRoot Elkies28.K28R079.datum042.translatedRoot
    Elkies28.K28R079.datum040.exponent Elkies28.K28R079.datum041.exponent Elkies28.K28R079.datum042.exponent
    Elkies28.K28R079.datum040.root Elkies28.K28R079.datum041.root Elkies28.K28R079.datum042.root
    15857 15858 15859
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum040 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum040 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum040 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum041 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum041 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum041 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum042 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum042 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum042 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15859, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136296) =
      [(15857, 2), (15858, 2), (15859, 2)])

/-- Fully split scalar CSR row 136297, above 173081. -/
theorem row_136297 : ordinaryPi (FullData.A.row (136297 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 173081) := ⟨Elkies28.K28R079.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136297 : Fin 149155) 173081
    Elkies28.K28R079.datum046.translatedRoot Elkies28.K28R079.datum047.translatedRoot Elkies28.K28R079.datum048.translatedRoot
    Elkies28.K28R079.datum046.exponent Elkies28.K28R079.datum047.exponent Elkies28.K28R079.datum048.exponent
    Elkies28.K28R079.datum046.root Elkies28.K28R079.datum047.root Elkies28.K28R079.datum048.root
    15863 15864 15865
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum046 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum046 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum046 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum047 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum047 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum047 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15864, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum048 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum048 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum048 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15865, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136297) =
      [(15863, 2), (15864, 2), (15865, 2)])

/-- Fully split scalar CSR row 136298, above 173099. -/
theorem row_136298 : ordinaryPi (FullData.A.row (136298 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 173099) := ⟨Elkies28.K28R079.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136298 : Fin 149155) 173099
    Elkies28.K28R079.datum049.translatedRoot Elkies28.K28R079.datum050.translatedRoot Elkies28.K28R079.datum051.translatedRoot
    Elkies28.K28R079.datum049.exponent Elkies28.K28R079.datum050.exponent Elkies28.K28R079.datum051.exponent
    Elkies28.K28R079.datum049.root Elkies28.K28R079.datum050.root Elkies28.K28R079.datum051.root
    15866 15867 15868
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum049 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum049 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum049 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum050 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum050 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum050 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum051 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum051 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum051 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15868, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136298) =
      [(15866, 2), (15867, 2), (15868, 2)])

/-- Fully split scalar CSR row 136299, above 173141. -/
theorem row_136299 : ordinaryPi (FullData.A.row (136299 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 173141) := ⟨Elkies28.K28R079.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136299 : Fin 149155) 173141
    Elkies28.K28R079.datum053.translatedRoot Elkies28.K28R079.datum054.translatedRoot Elkies28.K28R079.datum055.translatedRoot
    Elkies28.K28R079.datum053.exponent Elkies28.K28R079.datum054.exponent Elkies28.K28R079.datum055.exponent
    Elkies28.K28R079.datum053.root Elkies28.K28R079.datum054.root Elkies28.K28R079.datum055.root
    15870 15871 15872
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum053 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum053 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum053 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15870, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum054 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum054 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum054 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15871, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum055 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum055 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum055 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15872, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136299) =
      [(15870, 2), (15871, 2), (15872, 2)])

/-- Fully split scalar CSR row 136300, above 173149. -/
theorem row_136300 : ordinaryPi (FullData.A.row (136300 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 173149) := ⟨Elkies28.K28R079.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136300 : Fin 149155) 173149
    Elkies28.K28R079.datum056.translatedRoot Elkies28.K28R079.datum057.translatedRoot Elkies28.K28R079.datum058.translatedRoot
    Elkies28.K28R079.datum056.exponent Elkies28.K28R079.datum057.exponent Elkies28.K28R079.datum058.exponent
    Elkies28.K28R079.datum056.root Elkies28.K28R079.datum057.root Elkies28.K28R079.datum058.root
    15873 15874 15875
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum056 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum056 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum056 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum057 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum057 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum057 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum058 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum058 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum058 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15875, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136300) =
      [(15873, 2), (15874, 2), (15875, 2)])

/-- Fully split scalar CSR row 136301, above 173207. -/
theorem row_136301 : ordinaryPi (FullData.A.row (136301 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 173207) := ⟨Elkies28.K28R079.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136301 : Fin 149155) 173207
    Elkies28.K28R079.datum062.translatedRoot Elkies28.K28R079.datum063.translatedRoot Elkies28.K28R079.datum064.translatedRoot
    Elkies28.K28R079.datum062.exponent Elkies28.K28R079.datum063.exponent Elkies28.K28R079.datum064.exponent
    Elkies28.K28R079.datum062.root Elkies28.K28R079.datum063.root Elkies28.K28R079.datum064.root
    15879 15880 15881
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum062 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum062 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum062 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum063 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum063 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum063 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum064 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum064 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum064 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15881, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136301) =
      [(15879, 2), (15880, 2), (15881, 2)])

/-- Fully split scalar CSR row 136302, above 173263. -/
theorem row_136302 : ordinaryPi (FullData.A.row (136302 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 173263) := ⟨Elkies28.K28R079.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136302 : Fin 149155) 173263
    Elkies28.K28R079.datum067.translatedRoot Elkies28.K28R079.datum068.translatedRoot Elkies28.K28R079.datum069.translatedRoot
    Elkies28.K28R079.datum067.exponent Elkies28.K28R079.datum068.exponent Elkies28.K28R079.datum069.exponent
    Elkies28.K28R079.datum067.root Elkies28.K28R079.datum068.root Elkies28.K28R079.datum069.root
    15884 15885 15886
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum067 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum067 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum067 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum068 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum068 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum068 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum069 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum069 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum069 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15886, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136302) =
      [(15884, 2), (15885, 2), (15886, 2)])

/-- Fully split scalar CSR row 136303, above 173429. -/
theorem row_136303 : ordinaryPi (FullData.A.row (136303 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 173429) := ⟨Elkies28.K28R079.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136303 : Fin 149155) 173429
    Elkies28.K28R079.datum074.translatedRoot Elkies28.K28R079.datum075.translatedRoot Elkies28.K28R079.datum076.translatedRoot
    Elkies28.K28R079.datum074.exponent Elkies28.K28R079.datum075.exponent Elkies28.K28R079.datum076.exponent
    Elkies28.K28R079.datum074.root Elkies28.K28R079.datum075.root Elkies28.K28R079.datum076.root
    15891 15892 15893
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum074 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum074 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum074 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum075 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum075 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum075 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum076 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum076 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum076 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15893, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136303) =
      [(15891, 2), (15892, 2), (15893, 2)])

/-- Fully split scalar CSR row 136304, above 173473. -/
theorem row_136304 : ordinaryPi (FullData.A.row (136304 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 173473) := ⟨Elkies28.K28R079.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136304 : Fin 149155) 173473
    Elkies28.K28R079.datum078.translatedRoot Elkies28.K28R079.datum079.translatedRoot Elkies28.K28R079.datum080.translatedRoot
    Elkies28.K28R079.datum078.exponent Elkies28.K28R079.datum079.exponent Elkies28.K28R079.datum080.exponent
    Elkies28.K28R079.datum078.root Elkies28.K28R079.datum079.root Elkies28.K28R079.datum080.root
    15895 15896 15897
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum078 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum078 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum078 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum079 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum079 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum079 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum080 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum080 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum080 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15897, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136304) =
      [(15895, 2), (15896, 2), (15897, 2)])

/-- Fully split scalar CSR row 136305, above 173531. -/
theorem row_136305 : ordinaryPi (FullData.A.row (136305 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 173531) := ⟨Elkies28.K28R079.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136305 : Fin 149155) 173531
    Elkies28.K28R079.datum084.translatedRoot Elkies28.K28R079.datum085.translatedRoot Elkies28.K28R079.datum086.translatedRoot
    Elkies28.K28R079.datum084.exponent Elkies28.K28R079.datum085.exponent Elkies28.K28R079.datum086.exponent
    Elkies28.K28R079.datum084.root Elkies28.K28R079.datum085.root Elkies28.K28R079.datum086.root
    15901 15902 15903
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum084 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum084 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum084 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum085 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum085 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum085 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum086 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum086 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum086 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15903, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136305) =
      [(15901, 2), (15902, 2), (15903, 2)])

/-- Fully split scalar CSR row 136306, above 173561. -/
theorem row_136306 : ordinaryPi (FullData.A.row (136306 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 173561) := ⟨Elkies28.K28R079.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136306 : Fin 149155) 173561
    Elkies28.K28R079.datum090.translatedRoot Elkies28.K28R079.datum091.translatedRoot Elkies28.K28R079.datum092.translatedRoot
    Elkies28.K28R079.datum090.exponent Elkies28.K28R079.datum091.exponent Elkies28.K28R079.datum092.exponent
    Elkies28.K28R079.datum090.root Elkies28.K28R079.datum091.root Elkies28.K28R079.datum092.root
    15907 15908 15909
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum090 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum090 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum090 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15907, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum091 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum091 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum091 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum092 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum092 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum092 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15909, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136306) =
      [(15907, 2), (15908, 2), (15909, 2)])

/-- Fully split scalar CSR row 136307, above 173573. -/
theorem row_136307 : ordinaryPi (FullData.A.row (136307 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 173573) := ⟨Elkies28.K28R079.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136307 : Fin 149155) 173573
    Elkies28.K28R079.datum093.translatedRoot Elkies28.K28R079.datum094.translatedRoot Elkies28.K28R079.datum095.translatedRoot
    Elkies28.K28R079.datum093.exponent Elkies28.K28R079.datum094.exponent Elkies28.K28R079.datum095.exponent
    Elkies28.K28R079.datum093.root Elkies28.K28R079.datum094.root Elkies28.K28R079.datum095.root
    15910 15911 15912
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum093 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum093 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum093 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum094 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum094 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum094 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum095 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum095 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum095 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15912, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136307) =
      [(15910, 2), (15911, 2), (15912, 2)])

/-- Fully split scalar CSR row 136308, above 173687. -/
theorem row_136308 : ordinaryPi (FullData.A.row (136308 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 173687) := ⟨Elkies28.K28R079.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136308 : Fin 149155) 173687
    Elkies28.K28R079.datum101.translatedRoot Elkies28.K28R079.datum102.translatedRoot Elkies28.K28R079.datum103.translatedRoot
    Elkies28.K28R079.datum101.exponent Elkies28.K28R079.datum102.exponent Elkies28.K28R079.datum103.exponent
    Elkies28.K28R079.datum101.root Elkies28.K28R079.datum102.root Elkies28.K28R079.datum103.root
    15918 15919 15920
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum101 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum101 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum101 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum102 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum102 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum102 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15919, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum103 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum103 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum103 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15920, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136308) =
      [(15918, 2), (15919, 2), (15920, 2)])

/-- Fully split scalar CSR row 136309, above 173807. -/
theorem row_136309 : ordinaryPi (FullData.A.row (136309 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 173807) := ⟨Elkies28.K28R079.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136309 : Fin 149155) 173807
    Elkies28.K28R079.datum109.translatedRoot Elkies28.K28R079.datum110.translatedRoot Elkies28.K28R079.datum111.translatedRoot
    Elkies28.K28R079.datum109.exponent Elkies28.K28R079.datum110.exponent Elkies28.K28R079.datum111.exponent
    Elkies28.K28R079.datum109.root Elkies28.K28R079.datum110.root Elkies28.K28R079.datum111.root
    15926 15927 15928
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum109 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum109 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum109 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15926, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum110 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum110 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum110 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum111 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum111 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum111 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15928, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136309) =
      [(15926, 2), (15927, 2), (15928, 2)])

/-- Fully split scalar CSR row 136310, above 174061. -/
theorem row_136310 : ordinaryPi (FullData.A.row (136310 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 174061) := ⟨Elkies28.K28R079.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136310 : Fin 149155) 174061
    Elkies28.K28R079.datum125.translatedRoot Elkies28.K28R079.datum126.translatedRoot Elkies28.K28R079.datum127.translatedRoot
    Elkies28.K28R079.datum125.exponent Elkies28.K28R079.datum126.exponent Elkies28.K28R079.datum127.exponent
    Elkies28.K28R079.datum125.root Elkies28.K28R079.datum126.root Elkies28.K28R079.datum127.root
    15942 15943 15944
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum125 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum125 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum125 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15942, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum126 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum126 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum126 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15943, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum127 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum127 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum127 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15944, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136310) =
      [(15942, 2), (15943, 2), (15944, 2)])

/-- Fully split scalar CSR row 136311, above 174077. -/
theorem row_136311 : ordinaryPi (FullData.A.row (136311 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 174077) := ⟨Elkies28.K28R079.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136311 : Fin 149155) 174077
    Elkies28.K28R079.datum129.translatedRoot Elkies28.K28R079.datum130.translatedRoot Elkies28.K28R079.datum131.translatedRoot
    Elkies28.K28R079.datum129.exponent Elkies28.K28R079.datum130.exponent Elkies28.K28R079.datum131.exponent
    Elkies28.K28R079.datum129.root Elkies28.K28R079.datum130.root Elkies28.K28R079.datum131.root
    15946 15947 15948
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum129 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum129 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum129 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum130 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum130 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum130 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum131 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum131 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum131 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15948, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136311) =
      [(15946, 2), (15947, 2), (15948, 2)])

/-- Fully split scalar CSR row 136312, above 174241. -/
theorem row_136312 : ordinaryPi (FullData.A.row (136312 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 174241) := ⟨Elkies28.K28R079.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136312 : Fin 149155) 174241
    Elkies28.K28R079.datum139.translatedRoot Elkies28.K28R079.datum140.translatedRoot Elkies28.K28R079.datum141.translatedRoot
    Elkies28.K28R079.datum139.exponent Elkies28.K28R079.datum140.exponent Elkies28.K28R079.datum141.exponent
    Elkies28.K28R079.datum139.root Elkies28.K28R079.datum140.root Elkies28.K28R079.datum141.root
    15956 15957 15958
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum139 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum139 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum139 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum140 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum140 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum140 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum141 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum141 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum141 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15958, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136312) =
      [(15956, 2), (15957, 2), (15958, 2)])

/-- Fully split scalar CSR row 136313, above 174289. -/
theorem row_136313 : ordinaryPi (FullData.A.row (136313 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 174289) := ⟨Elkies28.K28R079.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136313 : Fin 149155) 174289
    Elkies28.K28R079.datum145.translatedRoot Elkies28.K28R079.datum146.translatedRoot Elkies28.K28R079.datum147.translatedRoot
    Elkies28.K28R079.datum145.exponent Elkies28.K28R079.datum146.exponent Elkies28.K28R079.datum147.exponent
    Elkies28.K28R079.datum145.root Elkies28.K28R079.datum146.root Elkies28.K28R079.datum147.root
    15962 15963 15964
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum145 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum145 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum145 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum146 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum146 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum146 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum147 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum147 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum147 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15964, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136313) =
      [(15962, 2), (15963, 2), (15964, 2)])

/-- Fully split scalar CSR row 136314, above 174481. -/
theorem row_136314 : ordinaryPi (FullData.A.row (136314 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 174481) := ⟨Elkies28.K28R079.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136314 : Fin 149155) 174481
    Elkies28.K28R079.datum160.translatedRoot Elkies28.K28R079.datum161.translatedRoot Elkies28.K28R079.datum162.translatedRoot
    Elkies28.K28R079.datum160.exponent Elkies28.K28R079.datum161.exponent Elkies28.K28R079.datum162.exponent
    Elkies28.K28R079.datum160.root Elkies28.K28R079.datum161.root Elkies28.K28R079.datum162.root
    15977 15978 15979
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum160 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum160 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum160 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum161 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum161 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum161 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum162 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum162 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum162 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15979, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136314) =
      [(15977, 2), (15978, 2), (15979, 2)])

/-- Fully split scalar CSR row 136315, above 174491. -/
theorem row_136315 : ordinaryPi (FullData.A.row (136315 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 174491) := ⟨Elkies28.K28R079.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136315 : Fin 149155) 174491
    Elkies28.K28R079.datum163.translatedRoot Elkies28.K28R079.datum164.translatedRoot Elkies28.K28R079.datum165.translatedRoot
    Elkies28.K28R079.datum163.exponent Elkies28.K28R079.datum164.exponent Elkies28.K28R079.datum165.exponent
    Elkies28.K28R079.datum163.root Elkies28.K28R079.datum164.root Elkies28.K28R079.datum165.root
    15980 15981 15982
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum163 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum163 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum163 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum164 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum164 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum164 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum165 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum165 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum165 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15982, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136315) =
      [(15980, 2), (15981, 2), (15982, 2)])

/-- Fully split scalar CSR row 136316, above 174533. -/
theorem row_136316 : ordinaryPi (FullData.A.row (136316 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 174533) := ⟨Elkies28.K28R079.datum166.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136316 : Fin 149155) 174533
    Elkies28.K28R079.datum166.translatedRoot Elkies28.K28R079.datum167.translatedRoot Elkies28.K28R079.datum168.translatedRoot
    Elkies28.K28R079.datum166.exponent Elkies28.K28R079.datum167.exponent Elkies28.K28R079.datum168.exponent
    Elkies28.K28R079.datum166.root Elkies28.K28R079.datum167.root Elkies28.K28R079.datum168.root
    15983 15984 15985
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum166 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum166 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum166 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15983, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum167 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum167 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum167 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum168 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum168 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum168 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15985, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136316) =
      [(15983, 2), (15984, 2), (15985, 2)])

/-- Fully split scalar CSR row 136317, above 174583. -/
theorem row_136317 : ordinaryPi (FullData.A.row (136317 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 174583) := ⟨Elkies28.K28R079.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136317 : Fin 149155) 174583
    Elkies28.K28R079.datum170.translatedRoot Elkies28.K28R079.datum171.translatedRoot Elkies28.K28R079.datum172.translatedRoot
    Elkies28.K28R079.datum170.exponent Elkies28.K28R079.datum171.exponent Elkies28.K28R079.datum172.exponent
    Elkies28.K28R079.datum170.root Elkies28.K28R079.datum171.root Elkies28.K28R079.datum172.root
    15987 15988 15989
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum170 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum170 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum170 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum171 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum171 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum171 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum172 ∈ Elkies28.K28C079.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum172 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum172 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15989, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136317) =
      [(15987, 2), (15988, 2), (15989, 2)])

/-- Fully split scalar CSR row 136318, above 174749. -/
theorem row_136318 : ordinaryPi (FullData.A.row (136318 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 174749) := ⟨Elkies28.K28R079.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136318 : Fin 149155) 174749
    Elkies28.K28R079.datum184.translatedRoot Elkies28.K28R079.datum185.translatedRoot Elkies28.K28R079.datum186.translatedRoot
    Elkies28.K28R079.datum184.exponent Elkies28.K28R079.datum185.exponent Elkies28.K28R079.datum186.exponent
    Elkies28.K28R079.datum184.root Elkies28.K28R079.datum185.root Elkies28.K28R079.datum186.root
    16001 16002 16003
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum184 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum184 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum184 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum185 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum185 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum185 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum186 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum186 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum186 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16003, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136318) =
      [(16001, 2), (16002, 2), (16003, 2)])

/-- Fully split scalar CSR row 136319, above 174859. -/
theorem row_136319 : ordinaryPi (FullData.A.row (136319 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 174859) := ⟨Elkies28.K28R079.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136319 : Fin 149155) 174859
    Elkies28.K28R079.datum191.translatedRoot Elkies28.K28R079.datum192.translatedRoot Elkies28.K28R079.datum193.translatedRoot
    Elkies28.K28R079.datum191.exponent Elkies28.K28R079.datum192.exponent Elkies28.K28R079.datum193.exponent
    Elkies28.K28R079.datum191.root Elkies28.K28R079.datum192.root Elkies28.K28R079.datum193.root
    16008 16009 16010
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum191 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum191 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum191 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum192 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum192 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum192 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16009, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum193 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum193 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum193 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16010, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136319) =
      [(16008, 2), (16009, 2), (16010, 2)])

/-- Fully split scalar CSR row 136320, above 174877. -/
theorem row_136320 : ordinaryPi (FullData.A.row (136320 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 174877) := ⟨Elkies28.K28R079.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136320 : Fin 149155) 174877
    Elkies28.K28R079.datum194.translatedRoot Elkies28.K28R079.datum195.translatedRoot Elkies28.K28R079.datum196.translatedRoot
    Elkies28.K28R079.datum194.exponent Elkies28.K28R079.datum195.exponent Elkies28.K28R079.datum196.exponent
    Elkies28.K28R079.datum194.root Elkies28.K28R079.datum195.root Elkies28.K28R079.datum196.root
    16011 16012 16013
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum194 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum194 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum194 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum195 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum195 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum195 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum196 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum196 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum196 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R079.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R079.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16013, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136320) =
      [(16011, 2), (16012, 2), (16013, 2)])

/-- Fully split scalar CSR row 136321, above 174943. -/
theorem row_136321 : ordinaryPi (FullData.A.row (136321 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 174943) := ⟨Elkies28.K28R080.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136321 : Fin 149155) 174943
    Elkies28.K28R080.datum000.translatedRoot Elkies28.K28R080.datum001.translatedRoot Elkies28.K28R080.datum002.translatedRoot
    Elkies28.K28R080.datum000.exponent Elkies28.K28R080.datum001.exponent Elkies28.K28R080.datum002.exponent
    Elkies28.K28R080.datum000.root Elkies28.K28R080.datum001.root Elkies28.K28R080.datum002.root
    16017 16018 16019
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum000 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum000 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum000 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum001 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum001 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum001 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum002 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum002 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum002 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16019, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136321) =
      [(16017, 2), (16018, 2), (16019, 2)])

/-- Fully split scalar CSR row 136322, above 174989. -/
theorem row_136322 : ordinaryPi (FullData.A.row (136322 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 174989) := ⟨Elkies28.K28R080.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136322 : Fin 149155) 174989
    Elkies28.K28R080.datum003.translatedRoot Elkies28.K28R080.datum004.translatedRoot Elkies28.K28R080.datum005.translatedRoot
    Elkies28.K28R080.datum003.exponent Elkies28.K28R080.datum004.exponent Elkies28.K28R080.datum005.exponent
    Elkies28.K28R080.datum003.root Elkies28.K28R080.datum004.root Elkies28.K28R080.datum005.root
    16020 16021 16022
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum003 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum003 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum003 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum004 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum004 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum004 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum005 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum005 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum005 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16022, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136322) =
      [(16020, 2), (16021, 2), (16022, 2)])

/-- Fully split scalar CSR row 136323, above 175013. -/
theorem row_136323 : ordinaryPi (FullData.A.row (136323 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 175013) := ⟨Elkies28.K28R080.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136323 : Fin 149155) 175013
    Elkies28.K28R080.datum007.translatedRoot Elkies28.K28R080.datum008.translatedRoot Elkies28.K28R080.datum009.translatedRoot
    Elkies28.K28R080.datum007.exponent Elkies28.K28R080.datum008.exponent Elkies28.K28R080.datum009.exponent
    Elkies28.K28R080.datum007.root Elkies28.K28R080.datum008.root Elkies28.K28R080.datum009.root
    16024 16025 16026
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum007 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum007 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum007 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum008 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum008 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum008 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum009 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum009 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum009 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16026, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136323) =
      [(16024, 2), (16025, 2), (16026, 2)])

/-- Fully split scalar CSR row 136324, above 175067. -/
theorem row_136324 : ordinaryPi (FullData.A.row (136324 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 175067) := ⟨Elkies28.K28R080.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136324 : Fin 149155) 175067
    Elkies28.K28R080.datum011.translatedRoot Elkies28.K28R080.datum012.translatedRoot Elkies28.K28R080.datum013.translatedRoot
    Elkies28.K28R080.datum011.exponent Elkies28.K28R080.datum012.exponent Elkies28.K28R080.datum013.exponent
    Elkies28.K28R080.datum011.root Elkies28.K28R080.datum012.root Elkies28.K28R080.datum013.root
    16028 16029 16030
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum011 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum011 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum011 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum012 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum012 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum012 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16029, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum013 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum013 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum013 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16030, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136324) =
      [(16028, 2), (16029, 2), (16030, 2)])

/-- Fully split scalar CSR row 136325, above 175103. -/
theorem row_136325 : ordinaryPi (FullData.A.row (136325 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 175103) := ⟨Elkies28.K28R080.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136325 : Fin 149155) 175103
    Elkies28.K28R080.datum016.translatedRoot Elkies28.K28R080.datum017.translatedRoot Elkies28.K28R080.datum018.translatedRoot
    Elkies28.K28R080.datum016.exponent Elkies28.K28R080.datum017.exponent Elkies28.K28R080.datum018.exponent
    Elkies28.K28R080.datum016.root Elkies28.K28R080.datum017.root Elkies28.K28R080.datum018.root
    16033 16034 16035
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum016 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum016 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum016 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum017 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum017 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum017 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum018 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum018 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum018 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16035, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136325) =
      [(16033, 2), (16034, 2), (16035, 2)])

/-- Fully split scalar CSR row 136326, above 175141. -/
theorem row_136326 : ordinaryPi (FullData.A.row (136326 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 175141) := ⟨Elkies28.K28R080.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136326 : Fin 149155) 175141
    Elkies28.K28R080.datum020.translatedRoot Elkies28.K28R080.datum021.translatedRoot Elkies28.K28R080.datum022.translatedRoot
    Elkies28.K28R080.datum020.exponent Elkies28.K28R080.datum021.exponent Elkies28.K28R080.datum022.exponent
    Elkies28.K28R080.datum020.root Elkies28.K28R080.datum021.root Elkies28.K28R080.datum022.root
    16037 16038 16039
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum020 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum020 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum020 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum021 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum021 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum021 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum022 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum022 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum022 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16039, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136326) =
      [(16037, 2), (16038, 2), (16039, 2)])

/-- Fully split scalar CSR row 136327, above 175211. -/
theorem row_136327 : ordinaryPi (FullData.A.row (136327 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 175211) := ⟨Elkies28.K28R080.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136327 : Fin 149155) 175211
    Elkies28.K28R080.datum023.translatedRoot Elkies28.K28R080.datum024.translatedRoot Elkies28.K28R080.datum025.translatedRoot
    Elkies28.K28R080.datum023.exponent Elkies28.K28R080.datum024.exponent Elkies28.K28R080.datum025.exponent
    Elkies28.K28R080.datum023.root Elkies28.K28R080.datum024.root Elkies28.K28R080.datum025.root
    16040 16041 16042
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum023 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum023 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum023 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16040, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum024 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum024 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum024 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16041, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum025 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum025 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum025 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16042, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136327) =
      [(16040, 2), (16041, 2), (16042, 2)])

/-- Fully split scalar CSR row 136328, above 175267. -/
theorem row_136328 : ordinaryPi (FullData.A.row (136328 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 175267) := ⟨Elkies28.K28R080.datum027.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136328 : Fin 149155) 175267
    Elkies28.K28R080.datum027.translatedRoot Elkies28.K28R080.datum028.translatedRoot Elkies28.K28R080.datum029.translatedRoot
    Elkies28.K28R080.datum027.exponent Elkies28.K28R080.datum028.exponent Elkies28.K28R080.datum029.exponent
    Elkies28.K28R080.datum027.root Elkies28.K28R080.datum028.root Elkies28.K28R080.datum029.root
    16044 16045 16046
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum027 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum027 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum027 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum028 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum028 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum028 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum029 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum029 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum029 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16046, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136328) =
      [(16044, 2), (16045, 2), (16046, 2)])

/-- Fully split scalar CSR row 136329, above 175277. -/
theorem row_136329 : ordinaryPi (FullData.A.row (136329 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 175277) := ⟨Elkies28.K28R080.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136329 : Fin 149155) 175277
    Elkies28.K28R080.datum030.translatedRoot Elkies28.K28R080.datum031.translatedRoot Elkies28.K28R080.datum032.translatedRoot
    Elkies28.K28R080.datum030.exponent Elkies28.K28R080.datum031.exponent Elkies28.K28R080.datum032.exponent
    Elkies28.K28R080.datum030.root Elkies28.K28R080.datum031.root Elkies28.K28R080.datum032.root
    16047 16048 16049
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum030 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum030 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum030 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum031 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum031 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum031 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum032 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum032 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16049, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136329) =
      [(16047, 2), (16048, 2), (16049, 2)])

/-- Fully split scalar CSR row 136330, above 175333. -/
theorem row_136330 : ordinaryPi (FullData.A.row (136330 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 175333) := ⟨Elkies28.K28R080.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136330 : Fin 149155) 175333
    Elkies28.K28R080.datum035.translatedRoot Elkies28.K28R080.datum036.translatedRoot Elkies28.K28R080.datum037.translatedRoot
    Elkies28.K28R080.datum035.exponent Elkies28.K28R080.datum036.exponent Elkies28.K28R080.datum037.exponent
    Elkies28.K28R080.datum035.root Elkies28.K28R080.datum036.root Elkies28.K28R080.datum037.root
    16052 16053 16054
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum035 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum035 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum035 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum036 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum036 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum036 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum037 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum037 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum037 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16054, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136330) =
      [(16052, 2), (16053, 2), (16054, 2)])

/-- Fully split scalar CSR row 136331, above 175673. -/
theorem row_136331 : ordinaryPi (FullData.A.row (136331 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 175673) := ⟨Elkies28.K28R080.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136331 : Fin 149155) 175673
    Elkies28.K28R080.datum055.translatedRoot Elkies28.K28R080.datum056.translatedRoot Elkies28.K28R080.datum057.translatedRoot
    Elkies28.K28R080.datum055.exponent Elkies28.K28R080.datum056.exponent Elkies28.K28R080.datum057.exponent
    Elkies28.K28R080.datum055.root Elkies28.K28R080.datum056.root Elkies28.K28R080.datum057.root
    16072 16073 16074
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum055 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum055 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum055 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum056 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum056 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum056 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum057 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum057 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum057 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16074, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136331) =
      [(16072, 2), (16073, 2), (16074, 2)])

/-- Fully split scalar CSR row 136332, above 175691. -/
theorem row_136332 : ordinaryPi (FullData.A.row (136332 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 175691) := ⟨Elkies28.K28R080.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136332 : Fin 149155) 175691
    Elkies28.K28R080.datum059.translatedRoot Elkies28.K28R080.datum060.translatedRoot Elkies28.K28R080.datum061.translatedRoot
    Elkies28.K28R080.datum059.exponent Elkies28.K28R080.datum060.exponent Elkies28.K28R080.datum061.exponent
    Elkies28.K28R080.datum059.root Elkies28.K28R080.datum060.root Elkies28.K28R080.datum061.root
    16076 16077 16078
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum059 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum059 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum059 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum060 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum060 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum060 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum061 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum061 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum061 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16078, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136332) =
      [(16076, 2), (16077, 2), (16078, 2)])

/-- Fully split scalar CSR row 136333, above 175699. -/
theorem row_136333 : ordinaryPi (FullData.A.row (136333 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 175699) := ⟨Elkies28.K28R080.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136333 : Fin 149155) 175699
    Elkies28.K28R080.datum062.translatedRoot Elkies28.K28R080.datum063.translatedRoot Elkies28.K28R080.datum064.translatedRoot
    Elkies28.K28R080.datum062.exponent Elkies28.K28R080.datum063.exponent Elkies28.K28R080.datum064.exponent
    Elkies28.K28R080.datum062.root Elkies28.K28R080.datum063.root Elkies28.K28R080.datum064.root
    16079 16080 16081
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum062 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum062 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum062 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum063 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum063 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum063 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum064 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum064 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum064 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16081, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136333) =
      [(16079, 2), (16080, 2), (16081, 2)])

/-- Fully split scalar CSR row 136334, above 175709. -/
theorem row_136334 : ordinaryPi (FullData.A.row (136334 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 175709) := ⟨Elkies28.K28R080.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136334 : Fin 149155) 175709
    Elkies28.K28R080.datum065.translatedRoot Elkies28.K28R080.datum066.translatedRoot Elkies28.K28R080.datum067.translatedRoot
    Elkies28.K28R080.datum065.exponent Elkies28.K28R080.datum066.exponent Elkies28.K28R080.datum067.exponent
    Elkies28.K28R080.datum065.root Elkies28.K28R080.datum066.root Elkies28.K28R080.datum067.root
    16082 16083 16084
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum065 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum065 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum065 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum066 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum066 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum066 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum067 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum067 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum067 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16084, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136334) =
      [(16082, 2), (16083, 2), (16084, 2)])

/-- Fully split scalar CSR row 136335, above 175723. -/
theorem row_136335 : ordinaryPi (FullData.A.row (136335 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 175723) := ⟨Elkies28.K28R080.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136335 : Fin 149155) 175723
    Elkies28.K28R080.datum068.translatedRoot Elkies28.K28R080.datum069.translatedRoot Elkies28.K28R080.datum070.translatedRoot
    Elkies28.K28R080.datum068.exponent Elkies28.K28R080.datum069.exponent Elkies28.K28R080.datum070.exponent
    Elkies28.K28R080.datum068.root Elkies28.K28R080.datum069.root Elkies28.K28R080.datum070.root
    16085 16086 16087
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum068 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum068 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum068 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum069 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum069 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum069 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum070 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum070 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum070 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16087, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136335) =
      [(16085, 2), (16086, 2), (16087, 2)])

/-- Fully split scalar CSR row 136336, above 175757. -/
theorem row_136336 : ordinaryPi (FullData.A.row (136336 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 175757) := ⟨Elkies28.K28R080.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136336 : Fin 149155) 175757
    Elkies28.K28R080.datum072.translatedRoot Elkies28.K28R080.datum073.translatedRoot Elkies28.K28R080.datum074.translatedRoot
    Elkies28.K28R080.datum072.exponent Elkies28.K28R080.datum073.exponent Elkies28.K28R080.datum074.exponent
    Elkies28.K28R080.datum072.root Elkies28.K28R080.datum073.root Elkies28.K28R080.datum074.root
    16089 16090 16091
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum072 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum072 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum072 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16089, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum073 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum073 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum073 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum074 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum074 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum074 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16091, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136336) =
      [(16089, 2), (16090, 2), (16091, 2)])

/-- Fully split scalar CSR row 136337, above 175829. -/
theorem row_136337 : ordinaryPi (FullData.A.row (136337 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 175829) := ⟨Elkies28.K28R080.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136337 : Fin 149155) 175829
    Elkies28.K28R080.datum078.translatedRoot Elkies28.K28R080.datum079.translatedRoot Elkies28.K28R080.datum080.translatedRoot
    Elkies28.K28R080.datum078.exponent Elkies28.K28R080.datum079.exponent Elkies28.K28R080.datum080.exponent
    Elkies28.K28R080.datum078.root Elkies28.K28R080.datum079.root Elkies28.K28R080.datum080.root
    16095 16096 16097
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum078 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum078 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum078 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum079 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum079 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum079 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum080 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum080 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum080 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16097, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136337) =
      [(16095, 2), (16096, 2), (16097, 2)])

/-- Fully split scalar CSR row 136338, above 175843. -/
theorem row_136338 : ordinaryPi (FullData.A.row (136338 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 175843) := ⟨Elkies28.K28R080.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136338 : Fin 149155) 175843
    Elkies28.K28R080.datum082.translatedRoot Elkies28.K28R080.datum083.translatedRoot Elkies28.K28R080.datum084.translatedRoot
    Elkies28.K28R080.datum082.exponent Elkies28.K28R080.datum083.exponent Elkies28.K28R080.datum084.exponent
    Elkies28.K28R080.datum082.root Elkies28.K28R080.datum083.root Elkies28.K28R080.datum084.root
    16099 16100 16101
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum082 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum082 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum082 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum083 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum083 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum083 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum084 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum084 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum084 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16101, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136338) =
      [(16099, 2), (16100, 2), (16101, 2)])

/-- Fully split scalar CSR row 136339, above 175991. -/
theorem row_136339 : ordinaryPi (FullData.A.row (136339 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 175991) := ⟨Elkies28.K28R080.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136339 : Fin 149155) 175991
    Elkies28.K28R080.datum094.translatedRoot Elkies28.K28R080.datum095.translatedRoot Elkies28.K28R080.datum096.translatedRoot
    Elkies28.K28R080.datum094.exponent Elkies28.K28R080.datum095.exponent Elkies28.K28R080.datum096.exponent
    Elkies28.K28R080.datum094.root Elkies28.K28R080.datum095.root Elkies28.K28R080.datum096.root
    16111 16112 16113
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum094 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum094 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum094 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum095 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum095 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum095 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16112, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum096 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum096 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum096 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16113, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136339) =
      [(16111, 2), (16112, 2), (16113, 2)])

/-- Fully split scalar CSR row 136340, above 176207. -/
theorem row_136340 : ordinaryPi (FullData.A.row (136340 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 176207) := ⟨Elkies28.K28R080.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136340 : Fin 149155) 176207
    Elkies28.K28R080.datum109.translatedRoot Elkies28.K28R080.datum110.translatedRoot Elkies28.K28R080.datum111.translatedRoot
    Elkies28.K28R080.datum109.exponent Elkies28.K28R080.datum110.exponent Elkies28.K28R080.datum111.exponent
    Elkies28.K28R080.datum109.root Elkies28.K28R080.datum110.root Elkies28.K28R080.datum111.root
    16126 16127 16128
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum109 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum109 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum109 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum110 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum110 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum110 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum111 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum111 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum111 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16128, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136340) =
      [(16126, 2), (16127, 2), (16128, 2)])

/-- Fully split scalar CSR row 136341, above 176303. -/
theorem row_136341 : ordinaryPi (FullData.A.row (136341 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 176303) := ⟨Elkies28.K28R080.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136341 : Fin 149155) 176303
    Elkies28.K28R080.datum115.translatedRoot Elkies28.K28R080.datum116.translatedRoot Elkies28.K28R080.datum117.translatedRoot
    Elkies28.K28R080.datum115.exponent Elkies28.K28R080.datum116.exponent Elkies28.K28R080.datum117.exponent
    Elkies28.K28R080.datum115.root Elkies28.K28R080.datum116.root Elkies28.K28R080.datum117.root
    16132 16133 16134
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum115 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum115 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum115 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum116 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum116 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum116 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum117 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum117 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum117 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16134, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136341) =
      [(16132, 2), (16133, 2), (16134, 2)])

/-- Fully split scalar CSR row 136342, above 176353. -/
theorem row_136342 : ordinaryPi (FullData.A.row (136342 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 176353) := ⟨Elkies28.K28R080.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136342 : Fin 149155) 176353
    Elkies28.K28R080.datum122.translatedRoot Elkies28.K28R080.datum123.translatedRoot Elkies28.K28R080.datum124.translatedRoot
    Elkies28.K28R080.datum122.exponent Elkies28.K28R080.datum123.exponent Elkies28.K28R080.datum124.exponent
    Elkies28.K28R080.datum122.root Elkies28.K28R080.datum123.root Elkies28.K28R080.datum124.root
    16139 16140 16141
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum122 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum122 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum122 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum123 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum123 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum123 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16140, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum124 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum124 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum124 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16141, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136342) =
      [(16139, 2), (16140, 2), (16141, 2)])

/-- Fully split scalar CSR row 136343, above 176551. -/
theorem row_136343 : ordinaryPi (FullData.A.row (136343 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 176551) := ⟨Elkies28.K28R080.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136343 : Fin 149155) 176551
    Elkies28.K28R080.datum135.translatedRoot Elkies28.K28R080.datum136.translatedRoot Elkies28.K28R080.datum137.translatedRoot
    Elkies28.K28R080.datum135.exponent Elkies28.K28R080.datum136.exponent Elkies28.K28R080.datum137.exponent
    Elkies28.K28R080.datum135.root Elkies28.K28R080.datum136.root Elkies28.K28R080.datum137.root
    16152 16153 16154
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum135 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum135 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum135 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum136 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum136 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum136 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum137 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum137 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum137 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16154, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136343) =
      [(16152, 2), (16153, 2), (16154, 2)])

/-- Fully split scalar CSR row 136344, above 176629. -/
theorem row_136344 : ordinaryPi (FullData.A.row (136344 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 176629) := ⟨Elkies28.K28R080.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136344 : Fin 149155) 176629
    Elkies28.K28R080.datum142.translatedRoot Elkies28.K28R080.datum143.translatedRoot Elkies28.K28R080.datum144.translatedRoot
    Elkies28.K28R080.datum142.exponent Elkies28.K28R080.datum143.exponent Elkies28.K28R080.datum144.exponent
    Elkies28.K28R080.datum142.root Elkies28.K28R080.datum143.root Elkies28.K28R080.datum144.root
    16159 16160 16161
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum142 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum142 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum142 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16159, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum143 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum143 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum143 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum144 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum144 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum144 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16161, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136344) =
      [(16159, 2), (16160, 2), (16161, 2)])

/-- Fully split scalar CSR row 136345, above 176779. -/
theorem row_136345 : ordinaryPi (FullData.A.row (136345 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 176779) := ⟨Elkies28.K28R080.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136345 : Fin 149155) 176779
    Elkies28.K28R080.datum151.translatedRoot Elkies28.K28R080.datum152.translatedRoot Elkies28.K28R080.datum153.translatedRoot
    Elkies28.K28R080.datum151.exponent Elkies28.K28R080.datum152.exponent Elkies28.K28R080.datum153.exponent
    Elkies28.K28R080.datum151.root Elkies28.K28R080.datum152.root Elkies28.K28R080.datum153.root
    16168 16169 16170
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum151 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum151 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum151 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum152 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum152 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum152 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum153 ∈ Elkies28.K28C080.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum153 ∈ Elkies28.K28T00N010.rawData := by
        rw [Elkies28.K28T00N010.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum153 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨16170, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136345) =
      [(16168, 2), (16169, 2), (16170, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
