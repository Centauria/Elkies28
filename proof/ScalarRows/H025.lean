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
/-- Fully split scalar CSR row 136146, above 164089. -/
theorem row_136146 : ordinaryPi (FullData.A.row (136146 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 164089) := ⟨Elkies28.K28R075.datum040.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136146 : Fin 149155) 164089
    Elkies28.K28R075.datum040.translatedRoot Elkies28.K28R075.datum041.translatedRoot Elkies28.K28R075.datum042.translatedRoot
    Elkies28.K28R075.datum040.exponent Elkies28.K28R075.datum041.exponent Elkies28.K28R075.datum042.exponent
    Elkies28.K28R075.datum040.root Elkies28.K28R075.datum041.root Elkies28.K28R075.datum042.root
    15057 15058 15059
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum040 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum040 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum040 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum041 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum041 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum041 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum042 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum042 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum042 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15059, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136146) =
      [(15057, 2), (15058, 2), (15059, 2)])

/-- Fully split scalar CSR row 136147, above 164093. -/
theorem row_136147 : ordinaryPi (FullData.A.row (136147 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 164093) := ⟨Elkies28.K28R075.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136147 : Fin 149155) 164093
    Elkies28.K28R075.datum043.translatedRoot Elkies28.K28R075.datum044.translatedRoot Elkies28.K28R075.datum045.translatedRoot
    Elkies28.K28R075.datum043.exponent Elkies28.K28R075.datum044.exponent Elkies28.K28R075.datum045.exponent
    Elkies28.K28R075.datum043.root Elkies28.K28R075.datum044.root Elkies28.K28R075.datum045.root
    15060 15061 15062
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum043 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum043 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum043 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum044 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum044 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum044 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum045 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum045 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum045 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15062, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136147) =
      [(15060, 2), (15061, 2), (15062, 2)])

/-- Fully split scalar CSR row 136148, above 164117. -/
theorem row_136148 : ordinaryPi (FullData.A.row (136148 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 164117) := ⟨Elkies28.K28R075.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136148 : Fin 149155) 164117
    Elkies28.K28R075.datum047.translatedRoot Elkies28.K28R075.datum048.translatedRoot Elkies28.K28R075.datum049.translatedRoot
    Elkies28.K28R075.datum047.exponent Elkies28.K28R075.datum048.exponent Elkies28.K28R075.datum049.exponent
    Elkies28.K28R075.datum047.root Elkies28.K28R075.datum048.root Elkies28.K28R075.datum049.root
    15064 15065 15066
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum047 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum047 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum047 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum048 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum048 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum048 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum049 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum049 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum049 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15066, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136148) =
      [(15064, 2), (15065, 2), (15066, 2)])

/-- Fully split scalar CSR row 136149, above 164201. -/
theorem row_136149 : ordinaryPi (FullData.A.row (136149 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 164201) := ⟨Elkies28.K28R075.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136149 : Fin 149155) 164201
    Elkies28.K28R075.datum053.translatedRoot Elkies28.K28R075.datum054.translatedRoot Elkies28.K28R075.datum055.translatedRoot
    Elkies28.K28R075.datum053.exponent Elkies28.K28R075.datum054.exponent Elkies28.K28R075.datum055.exponent
    Elkies28.K28R075.datum053.root Elkies28.K28R075.datum054.root Elkies28.K28R075.datum055.root
    15070 15071 15072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum053 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum053 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum053 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum054 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum054 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum054 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum055 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum055 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum055 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136149) =
      [(15070, 2), (15071, 2), (15072, 2)])

/-- Fully split scalar CSR row 136150, above 164279. -/
theorem row_136150 : ordinaryPi (FullData.A.row (136150 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 164279) := ⟨Elkies28.K28R075.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136150 : Fin 149155) 164279
    Elkies28.K28R075.datum059.translatedRoot Elkies28.K28R075.datum060.translatedRoot Elkies28.K28R075.datum061.translatedRoot
    Elkies28.K28R075.datum059.exponent Elkies28.K28R075.datum060.exponent Elkies28.K28R075.datum061.exponent
    Elkies28.K28R075.datum059.root Elkies28.K28R075.datum060.root Elkies28.K28R075.datum061.root
    15076 15077 15078
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum059 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum059 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum059 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum060 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum060 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum060 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum061 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum061 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum061 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15078, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136150) =
      [(15076, 2), (15077, 2), (15078, 2)])

/-- Fully split scalar CSR row 136151, above 164321. -/
theorem row_136151 : ordinaryPi (FullData.A.row (136151 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 164321) := ⟨Elkies28.K28R075.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136151 : Fin 149155) 164321
    Elkies28.K28R075.datum064.translatedRoot Elkies28.K28R075.datum065.translatedRoot Elkies28.K28R075.datum066.translatedRoot
    Elkies28.K28R075.datum064.exponent Elkies28.K28R075.datum065.exponent Elkies28.K28R075.datum066.exponent
    Elkies28.K28R075.datum064.root Elkies28.K28R075.datum065.root Elkies28.K28R075.datum066.root
    15081 15082 15083
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum064 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum064 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum064 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum065 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum065 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum065 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum066 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum066 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum066 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15083, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136151) =
      [(15081, 2), (15082, 2), (15083, 2)])

/-- Fully split scalar CSR row 136152, above 164341. -/
theorem row_136152 : ordinaryPi (FullData.A.row (136152 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 164341) := ⟨Elkies28.K28R075.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136152 : Fin 149155) 164341
    Elkies28.K28R075.datum067.translatedRoot Elkies28.K28R075.datum068.translatedRoot Elkies28.K28R075.datum069.translatedRoot
    Elkies28.K28R075.datum067.exponent Elkies28.K28R075.datum068.exponent Elkies28.K28R075.datum069.exponent
    Elkies28.K28R075.datum067.root Elkies28.K28R075.datum068.root Elkies28.K28R075.datum069.root
    15084 15085 15086
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum067 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum067 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum067 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum068 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum068 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum068 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum069 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum069 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum069 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15086, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136152) =
      [(15084, 2), (15085, 2), (15086, 2)])

/-- Fully split scalar CSR row 136153, above 164443. -/
theorem row_136153 : ordinaryPi (FullData.A.row (136153 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 164443) := ⟨Elkies28.K28R075.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136153 : Fin 149155) 164443
    Elkies28.K28R075.datum074.translatedRoot Elkies28.K28R075.datum075.translatedRoot Elkies28.K28R075.datum076.translatedRoot
    Elkies28.K28R075.datum074.exponent Elkies28.K28R075.datum075.exponent Elkies28.K28R075.datum076.exponent
    Elkies28.K28R075.datum074.root Elkies28.K28R075.datum075.root Elkies28.K28R075.datum076.root
    15091 15092 15093
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum074 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum074 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum074 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum075 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum075 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum075 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum076 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum076 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum076 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15093, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136153) =
      [(15091, 2), (15092, 2), (15093, 2)])

/-- Fully split scalar CSR row 136154, above 164513. -/
theorem row_136154 : ordinaryPi (FullData.A.row (136154 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 164513) := ⟨Elkies28.K28R075.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136154 : Fin 149155) 164513
    Elkies28.K28R075.datum078.translatedRoot Elkies28.K28R075.datum079.translatedRoot Elkies28.K28R075.datum080.translatedRoot
    Elkies28.K28R075.datum078.exponent Elkies28.K28R075.datum079.exponent Elkies28.K28R075.datum080.exponent
    Elkies28.K28R075.datum078.root Elkies28.K28R075.datum079.root Elkies28.K28R075.datum080.root
    15095 15096 15097
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum078 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum078 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum078 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum079 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum079 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum079 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum080 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum080 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum080 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15097, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136154) =
      [(15095, 2), (15096, 2), (15097, 2)])

/-- Fully split scalar CSR row 136155, above 164599. -/
theorem row_136155 : ordinaryPi (FullData.A.row (136155 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 164599) := ⟨Elkies28.K28R075.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136155 : Fin 149155) 164599
    Elkies28.K28R075.datum083.translatedRoot Elkies28.K28R075.datum084.translatedRoot Elkies28.K28R075.datum085.translatedRoot
    Elkies28.K28R075.datum083.exponent Elkies28.K28R075.datum084.exponent Elkies28.K28R075.datum085.exponent
    Elkies28.K28R075.datum083.root Elkies28.K28R075.datum084.root Elkies28.K28R075.datum085.root
    15100 15101 15102
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum083 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum083 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum083 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum084 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum084 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum084 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum085 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum085 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum085 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15102, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136155) =
      [(15100, 2), (15101, 2), (15102, 2)])

/-- Fully split scalar CSR row 136156, above 164837. -/
theorem row_136156 : ordinaryPi (FullData.A.row (136156 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 164837) := ⟨Elkies28.K28R075.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136156 : Fin 149155) 164837
    Elkies28.K28R075.datum098.translatedRoot Elkies28.K28R075.datum099.translatedRoot Elkies28.K28R075.datum100.translatedRoot
    Elkies28.K28R075.datum098.exponent Elkies28.K28R075.datum099.exponent Elkies28.K28R075.datum100.exponent
    Elkies28.K28R075.datum098.root Elkies28.K28R075.datum099.root Elkies28.K28R075.datum100.root
    15115 15116 15117
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum098 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum098 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum098 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum099 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum099 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum099 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum100 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum100 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum100 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15117, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136156) =
      [(15115, 2), (15116, 2), (15117, 2)])

/-- Fully split scalar CSR row 136157, above 164881. -/
theorem row_136157 : ordinaryPi (FullData.A.row (136157 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 164881) := ⟨Elkies28.K28R075.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136157 : Fin 149155) 164881
    Elkies28.K28R075.datum102.translatedRoot Elkies28.K28R075.datum103.translatedRoot Elkies28.K28R075.datum104.translatedRoot
    Elkies28.K28R075.datum102.exponent Elkies28.K28R075.datum103.exponent Elkies28.K28R075.datum104.exponent
    Elkies28.K28R075.datum102.root Elkies28.K28R075.datum103.root Elkies28.K28R075.datum104.root
    15119 15120 15121
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum102 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum102 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum102 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum103 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum103 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum103 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum104 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum104 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum104 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15121, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136157) =
      [(15119, 2), (15120, 2), (15121, 2)])

/-- Fully split scalar CSR row 136158, above 164911. -/
theorem row_136158 : ordinaryPi (FullData.A.row (136158 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 164911) := ⟨Elkies28.K28R075.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136158 : Fin 149155) 164911
    Elkies28.K28R075.datum105.translatedRoot Elkies28.K28R075.datum106.translatedRoot Elkies28.K28R075.datum107.translatedRoot
    Elkies28.K28R075.datum105.exponent Elkies28.K28R075.datum106.exponent Elkies28.K28R075.datum107.exponent
    Elkies28.K28R075.datum105.root Elkies28.K28R075.datum106.root Elkies28.K28R075.datum107.root
    15122 15123 15124
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum105 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum105 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum105 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum106 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum106 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum106 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum107 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum107 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum107 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15124, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136158) =
      [(15122, 2), (15123, 2), (15124, 2)])

/-- Fully split scalar CSR row 136159, above 164987. -/
theorem row_136159 : ordinaryPi (FullData.A.row (136159 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 164987) := ⟨Elkies28.K28R075.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136159 : Fin 149155) 164987
    Elkies28.K28R075.datum110.translatedRoot Elkies28.K28R075.datum111.translatedRoot Elkies28.K28R075.datum112.translatedRoot
    Elkies28.K28R075.datum110.exponent Elkies28.K28R075.datum111.exponent Elkies28.K28R075.datum112.exponent
    Elkies28.K28R075.datum110.root Elkies28.K28R075.datum111.root Elkies28.K28R075.datum112.root
    15127 15128 15129
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum110 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum110 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum110 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum111 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum111 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum111 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum112 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum112 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum112 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15129, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136159) =
      [(15127, 2), (15128, 2), (15129, 2)])

/-- Fully split scalar CSR row 136160, above 165133. -/
theorem row_136160 : ordinaryPi (FullData.A.row (136160 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 165133) := ⟨Elkies28.K28R075.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136160 : Fin 149155) 165133
    Elkies28.K28R075.datum118.translatedRoot Elkies28.K28R075.datum119.translatedRoot Elkies28.K28R075.datum120.translatedRoot
    Elkies28.K28R075.datum118.exponent Elkies28.K28R075.datum119.exponent Elkies28.K28R075.datum120.exponent
    Elkies28.K28R075.datum118.root Elkies28.K28R075.datum119.root Elkies28.K28R075.datum120.root
    15135 15136 15137
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum118 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum118 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum118 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum119 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum119 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum119 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum120 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum120 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum120 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15137, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136160) =
      [(15135, 2), (15136, 2), (15137, 2)])

/-- Fully split scalar CSR row 136161, above 165229. -/
theorem row_136161 : ordinaryPi (FullData.A.row (136161 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 165229) := ⟨Elkies28.K28R075.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136161 : Fin 149155) 165229
    Elkies28.K28R075.datum124.translatedRoot Elkies28.K28R075.datum125.translatedRoot Elkies28.K28R075.datum126.translatedRoot
    Elkies28.K28R075.datum124.exponent Elkies28.K28R075.datum125.exponent Elkies28.K28R075.datum126.exponent
    Elkies28.K28R075.datum124.root Elkies28.K28R075.datum125.root Elkies28.K28R075.datum126.root
    15141 15142 15143
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum124 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum124 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum124 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum125 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum125 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum125 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum126 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum126 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum126 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15143, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136161) =
      [(15141, 2), (15142, 2), (15143, 2)])

/-- Fully split scalar CSR row 136162, above 165293. -/
theorem row_136162 : ordinaryPi (FullData.A.row (136162 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 165293) := ⟨Elkies28.K28R075.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136162 : Fin 149155) 165293
    Elkies28.K28R075.datum129.translatedRoot Elkies28.K28R075.datum130.translatedRoot Elkies28.K28R075.datum131.translatedRoot
    Elkies28.K28R075.datum129.exponent Elkies28.K28R075.datum130.exponent Elkies28.K28R075.datum131.exponent
    Elkies28.K28R075.datum129.root Elkies28.K28R075.datum130.root Elkies28.K28R075.datum131.root
    15146 15147 15148
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum129 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum129 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum129 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum130 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum130 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum130 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum131 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum131 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum131 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15148, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136162) =
      [(15146, 2), (15147, 2), (15148, 2)])

/-- Fully split scalar CSR row 136163, above 165383. -/
theorem row_136163 : ordinaryPi (FullData.A.row (136163 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 165383) := ⟨Elkies28.K28R075.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136163 : Fin 149155) 165383
    Elkies28.K28R075.datum133.translatedRoot Elkies28.K28R075.datum134.translatedRoot Elkies28.K28R075.datum135.translatedRoot
    Elkies28.K28R075.datum133.exponent Elkies28.K28R075.datum134.exponent Elkies28.K28R075.datum135.exponent
    Elkies28.K28R075.datum133.root Elkies28.K28R075.datum134.root Elkies28.K28R075.datum135.root
    15150 15151 15152
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum133 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum133 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum133 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum134 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum134 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum134 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum135 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum135 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum135 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15152, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136163) =
      [(15150, 2), (15151, 2), (15152, 2)])

/-- Fully split scalar CSR row 136164, above 165391. -/
theorem row_136164 : ordinaryPi (FullData.A.row (136164 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 165391) := ⟨Elkies28.K28R075.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136164 : Fin 149155) 165391
    Elkies28.K28R075.datum136.translatedRoot Elkies28.K28R075.datum137.translatedRoot Elkies28.K28R075.datum138.translatedRoot
    Elkies28.K28R075.datum136.exponent Elkies28.K28R075.datum137.exponent Elkies28.K28R075.datum138.exponent
    Elkies28.K28R075.datum136.root Elkies28.K28R075.datum137.root Elkies28.K28R075.datum138.root
    15153 15154 15155
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum136 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum136 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum136 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum137 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum137 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum137 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum138 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum138 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum138 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15155, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136164) =
      [(15153, 2), (15154, 2), (15155, 2)])

/-- Fully split scalar CSR row 136165, above 165443. -/
theorem row_136165 : ordinaryPi (FullData.A.row (136165 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 165443) := ⟨Elkies28.K28R075.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136165 : Fin 149155) 165443
    Elkies28.K28R075.datum141.translatedRoot Elkies28.K28R075.datum142.translatedRoot Elkies28.K28R075.datum143.translatedRoot
    Elkies28.K28R075.datum141.exponent Elkies28.K28R075.datum142.exponent Elkies28.K28R075.datum143.exponent
    Elkies28.K28R075.datum141.root Elkies28.K28R075.datum142.root Elkies28.K28R075.datum143.root
    15158 15159 15160
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum141 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum141 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum141 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum142 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum142 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum142 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15159, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum143 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum143 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum143 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15160, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136165) =
      [(15158, 2), (15159, 2), (15160, 2)])

/-- Fully split scalar CSR row 136166, above 165523. -/
theorem row_136166 : ordinaryPi (FullData.A.row (136166 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 165523) := ⟨Elkies28.K28R075.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136166 : Fin 149155) 165523
    Elkies28.K28R075.datum150.translatedRoot Elkies28.K28R075.datum151.translatedRoot Elkies28.K28R075.datum152.translatedRoot
    Elkies28.K28R075.datum150.exponent Elkies28.K28R075.datum151.exponent Elkies28.K28R075.datum152.exponent
    Elkies28.K28R075.datum150.root Elkies28.K28R075.datum151.root Elkies28.K28R075.datum152.root
    15167 15168 15169
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum150 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum150 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum150 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15167, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum151 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum151 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum151 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15168, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum152 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum152 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum152 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15169, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136166) =
      [(15167, 2), (15168, 2), (15169, 2)])

/-- Fully split scalar CSR row 136167, above 165533. -/
theorem row_136167 : ordinaryPi (FullData.A.row (136167 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 165533) := ⟨Elkies28.K28R075.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136167 : Fin 149155) 165533
    Elkies28.K28R075.datum153.translatedRoot Elkies28.K28R075.datum154.translatedRoot Elkies28.K28R075.datum155.translatedRoot
    Elkies28.K28R075.datum153.exponent Elkies28.K28R075.datum154.exponent Elkies28.K28R075.datum155.exponent
    Elkies28.K28R075.datum153.root Elkies28.K28R075.datum154.root Elkies28.K28R075.datum155.root
    15170 15171 15172
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum153 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum153 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum153 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum154 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum154 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum154 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum155 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum155 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum155 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15172, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136167) =
      [(15170, 2), (15171, 2), (15172, 2)])

/-- Fully split scalar CSR row 136168, above 165541. -/
theorem row_136168 : ordinaryPi (FullData.A.row (136168 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 165541) := ⟨Elkies28.K28R075.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136168 : Fin 149155) 165541
    Elkies28.K28R075.datum156.translatedRoot Elkies28.K28R075.datum157.translatedRoot Elkies28.K28R075.datum158.translatedRoot
    Elkies28.K28R075.datum156.exponent Elkies28.K28R075.datum157.exponent Elkies28.K28R075.datum158.exponent
    Elkies28.K28R075.datum156.root Elkies28.K28R075.datum157.root Elkies28.K28R075.datum158.root
    15173 15174 15175
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum156 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum156 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum156 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum157 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum157 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum157 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum158 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum158 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum158 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15175, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136168) =
      [(15173, 2), (15174, 2), (15175, 2)])

/-- Fully split scalar CSR row 136169, above 165551. -/
theorem row_136169 : ordinaryPi (FullData.A.row (136169 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 165551) := ⟨Elkies28.K28R075.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136169 : Fin 149155) 165551
    Elkies28.K28R075.datum159.translatedRoot Elkies28.K28R075.datum160.translatedRoot Elkies28.K28R075.datum161.translatedRoot
    Elkies28.K28R075.datum159.exponent Elkies28.K28R075.datum160.exponent Elkies28.K28R075.datum161.exponent
    Elkies28.K28R075.datum159.root Elkies28.K28R075.datum160.root Elkies28.K28R075.datum161.root
    15176 15177 15178
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum159 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum159 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum159 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum160 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum160 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum160 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum161 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum161 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum161 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15178, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136169) =
      [(15176, 2), (15177, 2), (15178, 2)])

/-- Fully split scalar CSR row 136170, above 165559. -/
theorem row_136170 : ordinaryPi (FullData.A.row (136170 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 165559) := ⟨Elkies28.K28R075.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136170 : Fin 149155) 165559
    Elkies28.K28R075.datum163.translatedRoot Elkies28.K28R075.datum164.translatedRoot Elkies28.K28R075.datum165.translatedRoot
    Elkies28.K28R075.datum163.exponent Elkies28.K28R075.datum164.exponent Elkies28.K28R075.datum165.exponent
    Elkies28.K28R075.datum163.root Elkies28.K28R075.datum164.root Elkies28.K28R075.datum165.root
    15180 15181 15182
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum163 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum163 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum163 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15180, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum164 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum164 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum164 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15181, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum165 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum165 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum165 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15182, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136170) =
      [(15180, 2), (15181, 2), (15182, 2)])

/-- Fully split scalar CSR row 136171, above 165589. -/
theorem row_136171 : ordinaryPi (FullData.A.row (136171 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 165589) := ⟨Elkies28.K28R075.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136171 : Fin 149155) 165589
    Elkies28.K28R075.datum168.translatedRoot Elkies28.K28R075.datum169.translatedRoot Elkies28.K28R075.datum170.translatedRoot
    Elkies28.K28R075.datum168.exponent Elkies28.K28R075.datum169.exponent Elkies28.K28R075.datum170.exponent
    Elkies28.K28R075.datum168.root Elkies28.K28R075.datum169.root Elkies28.K28R075.datum170.root
    15185 15186 15187
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum168 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum168 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum168 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum169 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum169 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum169 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum170 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum170 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum170 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15187, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136171) =
      [(15185, 2), (15186, 2), (15187, 2)])

/-- Fully split scalar CSR row 136172, above 165611. -/
theorem row_136172 : ordinaryPi (FullData.A.row (136172 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 165611) := ⟨Elkies28.K28R075.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136172 : Fin 149155) 165611
    Elkies28.K28R075.datum171.translatedRoot Elkies28.K28R075.datum172.translatedRoot Elkies28.K28R075.datum173.translatedRoot
    Elkies28.K28R075.datum171.exponent Elkies28.K28R075.datum172.exponent Elkies28.K28R075.datum173.exponent
    Elkies28.K28R075.datum171.root Elkies28.K28R075.datum172.root Elkies28.K28R075.datum173.root
    15188 15189 15190
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum171 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum171 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum171 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum172 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum172 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum172 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum173 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum173 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum173 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15190, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136172) =
      [(15188, 2), (15189, 2), (15190, 2)])

/-- Fully split scalar CSR row 136173, above 165673. -/
theorem row_136173 : ordinaryPi (FullData.A.row (136173 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 165673) := ⟨Elkies28.K28R075.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136173 : Fin 149155) 165673
    Elkies28.K28R075.datum177.translatedRoot Elkies28.K28R075.datum178.translatedRoot Elkies28.K28R075.datum179.translatedRoot
    Elkies28.K28R075.datum177.exponent Elkies28.K28R075.datum178.exponent Elkies28.K28R075.datum179.exponent
    Elkies28.K28R075.datum177.root Elkies28.K28R075.datum178.root Elkies28.K28R075.datum179.root
    15194 15195 15196
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum177 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum177 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum177 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum178 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum178 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum178 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum179 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum179 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum179 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15196, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136173) =
      [(15194, 2), (15195, 2), (15196, 2)])

/-- Fully split scalar CSR row 136174, above 165703. -/
theorem row_136174 : ordinaryPi (FullData.A.row (136174 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 165703) := ⟨Elkies28.K28R075.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136174 : Fin 149155) 165703
    Elkies28.K28R075.datum181.translatedRoot Elkies28.K28R075.datum182.translatedRoot Elkies28.K28R075.datum183.translatedRoot
    Elkies28.K28R075.datum181.exponent Elkies28.K28R075.datum182.exponent Elkies28.K28R075.datum183.exponent
    Elkies28.K28R075.datum181.root Elkies28.K28R075.datum182.root Elkies28.K28R075.datum183.root
    15198 15199 15200
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum181 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum181 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum181 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum182 ∈ Elkies28.K28C075.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum182 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum182 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum183 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum183 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum183 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15200, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136174) =
      [(15198, 2), (15199, 2), (15200, 2)])

/-- Fully split scalar CSR row 136175, above 165749. -/
theorem row_136175 : ordinaryPi (FullData.A.row (136175 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 165749) := ⟨Elkies28.K28R075.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136175 : Fin 149155) 165749
    Elkies28.K28R075.datum188.translatedRoot Elkies28.K28R075.datum189.translatedRoot Elkies28.K28R075.datum190.translatedRoot
    Elkies28.K28R075.datum188.exponent Elkies28.K28R075.datum189.exponent Elkies28.K28R075.datum190.exponent
    Elkies28.K28R075.datum188.root Elkies28.K28R075.datum189.root Elkies28.K28R075.datum190.root
    15205 15206 15207
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum188 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum188 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum188 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum189 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum189 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum189 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum190 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum190 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum190 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15207, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136175) =
      [(15205, 2), (15206, 2), (15207, 2)])

/-- Fully split scalar CSR row 136176, above 165779. -/
theorem row_136176 : ordinaryPi (FullData.A.row (136176 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 165779) := ⟨Elkies28.K28R075.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136176 : Fin 149155) 165779
    Elkies28.K28R075.datum191.translatedRoot Elkies28.K28R075.datum192.translatedRoot Elkies28.K28R075.datum193.translatedRoot
    Elkies28.K28R075.datum191.exponent Elkies28.K28R075.datum192.exponent Elkies28.K28R075.datum193.exponent
    Elkies28.K28R075.datum191.root Elkies28.K28R075.datum192.root Elkies28.K28R075.datum193.root
    15208 15209 15210
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum191 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum191 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum191 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum192 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum192 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum192 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum193 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum193 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum193 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15210, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136176) =
      [(15208, 2), (15209, 2), (15210, 2)])

/-- Fully split scalar CSR row 136177, above 165883. -/
theorem row_136177 : ordinaryPi (FullData.A.row (136177 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 165883) := ⟨Elkies28.K28R075.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136177 : Fin 149155) 165883
    Elkies28.K28R075.datum197.translatedRoot Elkies28.K28R075.datum198.translatedRoot Elkies28.K28R075.datum199.translatedRoot
    Elkies28.K28R075.datum197.exponent Elkies28.K28R075.datum198.exponent Elkies28.K28R075.datum199.exponent
    Elkies28.K28R075.datum197.root Elkies28.K28R075.datum198.root Elkies28.K28R075.datum199.root
    15214 15215 15216
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum197 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum197 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum197 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum198 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum198 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum198 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15215, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum199 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum199 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum199 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R075.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15216, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136177) =
      [(15214, 2), (15215, 2), (15216, 2)])

/-- Fully split scalar CSR row 136178, above 165887. -/
theorem row_136178 : ordinaryPi (FullData.A.row (136178 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 165887) := ⟨Elkies28.K28R076.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136178 : Fin 149155) 165887
    Elkies28.K28R076.datum000.translatedRoot Elkies28.K28R076.datum001.translatedRoot Elkies28.K28R076.datum002.translatedRoot
    Elkies28.K28R076.datum000.exponent Elkies28.K28R076.datum001.exponent Elkies28.K28R076.datum002.exponent
    Elkies28.K28R076.datum000.root Elkies28.K28R076.datum001.root Elkies28.K28R076.datum002.root
    15217 15218 15219
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum000 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum000 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum000 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum001 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum001 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum001 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum002 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum002 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum002 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15219, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136178) =
      [(15217, 2), (15218, 2), (15219, 2)])

/-- Fully split scalar CSR row 136179, above 166013. -/
theorem row_136179 : ordinaryPi (FullData.A.row (136179 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 166013) := ⟨Elkies28.K28R076.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136179 : Fin 149155) 166013
    Elkies28.K28R076.datum007.translatedRoot Elkies28.K28R076.datum008.translatedRoot Elkies28.K28R076.datum009.translatedRoot
    Elkies28.K28R076.datum007.exponent Elkies28.K28R076.datum008.exponent Elkies28.K28R076.datum009.exponent
    Elkies28.K28R076.datum007.root Elkies28.K28R076.datum008.root Elkies28.K28R076.datum009.root
    15224 15225 15226
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum007 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum007 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum007 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum008 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum008 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum008 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum009 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum009 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum009 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15226, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136179) =
      [(15224, 2), (15225, 2), (15226, 2)])

/-- Fully split scalar CSR row 136180, above 166147. -/
theorem row_136180 : ordinaryPi (FullData.A.row (136180 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 166147) := ⟨Elkies28.K28R076.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136180 : Fin 149155) 166147
    Elkies28.K28R076.datum015.translatedRoot Elkies28.K28R076.datum016.translatedRoot Elkies28.K28R076.datum017.translatedRoot
    Elkies28.K28R076.datum015.exponent Elkies28.K28R076.datum016.exponent Elkies28.K28R076.datum017.exponent
    Elkies28.K28R076.datum015.root Elkies28.K28R076.datum016.root Elkies28.K28R076.datum017.root
    15232 15233 15234
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum015 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum015 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum015 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum016 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum016 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum016 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum017 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum017 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum017 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15234, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136180) =
      [(15232, 2), (15233, 2), (15234, 2)])

/-- Fully split scalar CSR row 136181, above 166151. -/
theorem row_136181 : ordinaryPi (FullData.A.row (136181 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 166151) := ⟨Elkies28.K28R076.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136181 : Fin 149155) 166151
    Elkies28.K28R076.datum018.translatedRoot Elkies28.K28R076.datum019.translatedRoot Elkies28.K28R076.datum020.translatedRoot
    Elkies28.K28R076.datum018.exponent Elkies28.K28R076.datum019.exponent Elkies28.K28R076.datum020.exponent
    Elkies28.K28R076.datum018.root Elkies28.K28R076.datum019.root Elkies28.K28R076.datum020.root
    15235 15236 15237
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum018 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum018 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum018 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15235, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum019 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum019 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum019 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15236, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum020 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum020 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum020 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15237, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136181) =
      [(15235, 2), (15236, 2), (15237, 2)])

/-- Fully split scalar CSR row 136182, above 166183. -/
theorem row_136182 : ordinaryPi (FullData.A.row (136182 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 166183) := ⟨Elkies28.K28R076.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136182 : Fin 149155) 166183
    Elkies28.K28R076.datum022.translatedRoot Elkies28.K28R076.datum023.translatedRoot Elkies28.K28R076.datum024.translatedRoot
    Elkies28.K28R076.datum022.exponent Elkies28.K28R076.datum023.exponent Elkies28.K28R076.datum024.exponent
    Elkies28.K28R076.datum022.root Elkies28.K28R076.datum023.root Elkies28.K28R076.datum024.root
    15239 15240 15241
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum022 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum022 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum022 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15239, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum023 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum023 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum023 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum024 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum024 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum024 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15241, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136182) =
      [(15239, 2), (15240, 2), (15241, 2)])

/-- Fully split scalar CSR row 136183, above 166237. -/
theorem row_136183 : ordinaryPi (FullData.A.row (136183 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 166237) := ⟨Elkies28.K28R076.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136183 : Fin 149155) 166237
    Elkies28.K28R076.datum026.translatedRoot Elkies28.K28R076.datum027.translatedRoot Elkies28.K28R076.datum028.translatedRoot
    Elkies28.K28R076.datum026.exponent Elkies28.K28R076.datum027.exponent Elkies28.K28R076.datum028.exponent
    Elkies28.K28R076.datum026.root Elkies28.K28R076.datum027.root Elkies28.K28R076.datum028.root
    15243 15244 15245
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum026 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum026 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum026 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum027 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum027 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum027 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum028 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum028 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum028 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15245, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136183) =
      [(15243, 2), (15244, 2), (15245, 2)])

/-- Fully split scalar CSR row 136184, above 166273. -/
theorem row_136184 : ordinaryPi (FullData.A.row (136184 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 166273) := ⟨Elkies28.K28R076.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136184 : Fin 149155) 166273
    Elkies28.K28R076.datum030.translatedRoot Elkies28.K28R076.datum031.translatedRoot Elkies28.K28R076.datum032.translatedRoot
    Elkies28.K28R076.datum030.exponent Elkies28.K28R076.datum031.exponent Elkies28.K28R076.datum032.exponent
    Elkies28.K28R076.datum030.root Elkies28.K28R076.datum031.root Elkies28.K28R076.datum032.root
    15247 15248 15249
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum030 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum030 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum030 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum031 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum031 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum031 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum032 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum032 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15249, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136184) =
      [(15247, 2), (15248, 2), (15249, 2)])

/-- Fully split scalar CSR row 136185, above 166319. -/
theorem row_136185 : ordinaryPi (FullData.A.row (136185 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 166319) := ⟨Elkies28.K28R076.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136185 : Fin 149155) 166319
    Elkies28.K28R076.datum036.translatedRoot Elkies28.K28R076.datum037.translatedRoot Elkies28.K28R076.datum038.translatedRoot
    Elkies28.K28R076.datum036.exponent Elkies28.K28R076.datum037.exponent Elkies28.K28R076.datum038.exponent
    Elkies28.K28R076.datum036.root Elkies28.K28R076.datum037.root Elkies28.K28R076.datum038.root
    15253 15254 15255
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum036 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum036 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum036 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum037 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum037 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum037 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum038 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum038 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum038 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15255, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136185) =
      [(15253, 2), (15254, 2), (15255, 2)])

/-- Fully split scalar CSR row 136186, above 166393. -/
theorem row_136186 : ordinaryPi (FullData.A.row (136186 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 166393) := ⟨Elkies28.K28R076.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136186 : Fin 149155) 166393
    Elkies28.K28R076.datum042.translatedRoot Elkies28.K28R076.datum043.translatedRoot Elkies28.K28R076.datum044.translatedRoot
    Elkies28.K28R076.datum042.exponent Elkies28.K28R076.datum043.exponent Elkies28.K28R076.datum044.exponent
    Elkies28.K28R076.datum042.root Elkies28.K28R076.datum043.root Elkies28.K28R076.datum044.root
    15259 15260 15261
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum042 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum042 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum042 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum043 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum043 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum043 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum044 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum044 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum044 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15261, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136186) =
      [(15259, 2), (15260, 2), (15261, 2)])

/-- Fully split scalar CSR row 136187, above 166399. -/
theorem row_136187 : ordinaryPi (FullData.A.row (136187 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 166399) := ⟨Elkies28.K28R076.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136187 : Fin 149155) 166399
    Elkies28.K28R076.datum045.translatedRoot Elkies28.K28R076.datum046.translatedRoot Elkies28.K28R076.datum047.translatedRoot
    Elkies28.K28R076.datum045.exponent Elkies28.K28R076.datum046.exponent Elkies28.K28R076.datum047.exponent
    Elkies28.K28R076.datum045.root Elkies28.K28R076.datum046.root Elkies28.K28R076.datum047.root
    15262 15263 15264
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum045 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum045 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum045 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15262, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum046 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum046 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum046 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum047 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum047 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum047 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15264, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136187) =
      [(15262, 2), (15263, 2), (15264, 2)])

/-- Fully split scalar CSR row 136188, above 166403. -/
theorem row_136188 : ordinaryPi (FullData.A.row (136188 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 166403) := ⟨Elkies28.K28R076.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136188 : Fin 149155) 166403
    Elkies28.K28R076.datum048.translatedRoot Elkies28.K28R076.datum049.translatedRoot Elkies28.K28R076.datum050.translatedRoot
    Elkies28.K28R076.datum048.exponent Elkies28.K28R076.datum049.exponent Elkies28.K28R076.datum050.exponent
    Elkies28.K28R076.datum048.root Elkies28.K28R076.datum049.root Elkies28.K28R076.datum050.root
    15265 15266 15267
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum048 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum048 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum048 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum049 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum049 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum049 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum050 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum050 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum050 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15267, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136188) =
      [(15265, 2), (15266, 2), (15267, 2)])

/-- Fully split scalar CSR row 136189, above 166409. -/
theorem row_136189 : ordinaryPi (FullData.A.row (136189 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 166409) := ⟨Elkies28.K28R076.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136189 : Fin 149155) 166409
    Elkies28.K28R076.datum051.translatedRoot Elkies28.K28R076.datum052.translatedRoot Elkies28.K28R076.datum053.translatedRoot
    Elkies28.K28R076.datum051.exponent Elkies28.K28R076.datum052.exponent Elkies28.K28R076.datum053.exponent
    Elkies28.K28R076.datum051.root Elkies28.K28R076.datum052.root Elkies28.K28R076.datum053.root
    15268 15269 15270
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum051 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum051 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum051 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum052 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum052 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum052 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15269, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum053 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum053 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum053 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15270, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136189) =
      [(15268, 2), (15269, 2), (15270, 2)])

/-- Fully split scalar CSR row 136190, above 166471. -/
theorem row_136190 : ordinaryPi (FullData.A.row (136190 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 166471) := ⟨Elkies28.K28R076.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136190 : Fin 149155) 166471
    Elkies28.K28R076.datum055.translatedRoot Elkies28.K28R076.datum056.translatedRoot Elkies28.K28R076.datum057.translatedRoot
    Elkies28.K28R076.datum055.exponent Elkies28.K28R076.datum056.exponent Elkies28.K28R076.datum057.exponent
    Elkies28.K28R076.datum055.root Elkies28.K28R076.datum056.root Elkies28.K28R076.datum057.root
    15272 15273 15274
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum055 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum055 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum055 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum056 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum056 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum056 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum057 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum057 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum057 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15274, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136190) =
      [(15272, 2), (15273, 2), (15274, 2)])

/-- Fully split scalar CSR row 136191, above 166541. -/
theorem row_136191 : ordinaryPi (FullData.A.row (136191 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 166541) := ⟨Elkies28.K28R076.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136191 : Fin 149155) 166541
    Elkies28.K28R076.datum059.translatedRoot Elkies28.K28R076.datum060.translatedRoot Elkies28.K28R076.datum061.translatedRoot
    Elkies28.K28R076.datum059.exponent Elkies28.K28R076.datum060.exponent Elkies28.K28R076.datum061.exponent
    Elkies28.K28R076.datum059.root Elkies28.K28R076.datum060.root Elkies28.K28R076.datum061.root
    15276 15277 15278
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum059 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum059 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum059 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum060 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum060 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum060 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum061 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum061 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum061 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15278, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136191) =
      [(15276, 2), (15277, 2), (15278, 2)])

/-- Fully split scalar CSR row 136192, above 166703. -/
theorem row_136192 : ordinaryPi (FullData.A.row (136192 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 166703) := ⟨Elkies28.K28R076.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136192 : Fin 149155) 166703
    Elkies28.K28R076.datum074.translatedRoot Elkies28.K28R076.datum075.translatedRoot Elkies28.K28R076.datum076.translatedRoot
    Elkies28.K28R076.datum074.exponent Elkies28.K28R076.datum075.exponent Elkies28.K28R076.datum076.exponent
    Elkies28.K28R076.datum074.root Elkies28.K28R076.datum075.root Elkies28.K28R076.datum076.root
    15291 15292 15293
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum074 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum074 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum074 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15291, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum075 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum075 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum075 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum076 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum076 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum076 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15293, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136192) =
      [(15291, 2), (15292, 2), (15293, 2)])

/-- Fully split scalar CSR row 136193, above 166807. -/
theorem row_136193 : ordinaryPi (FullData.A.row (136193 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 166807) := ⟨Elkies28.K28R076.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136193 : Fin 149155) 166807
    Elkies28.K28R076.datum078.translatedRoot Elkies28.K28R076.datum079.translatedRoot Elkies28.K28R076.datum080.translatedRoot
    Elkies28.K28R076.datum078.exponent Elkies28.K28R076.datum079.exponent Elkies28.K28R076.datum080.exponent
    Elkies28.K28R076.datum078.root Elkies28.K28R076.datum079.root Elkies28.K28R076.datum080.root
    15295 15296 15297
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum078 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum078 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum078 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15295, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum079 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum079 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum079 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum080 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum080 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum080 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15297, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136193) =
      [(15295, 2), (15296, 2), (15297, 2)])

/-- Fully split scalar CSR row 136194, above 166849. -/
theorem row_136194 : ordinaryPi (FullData.A.row (136194 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 166849) := ⟨Elkies28.K28R076.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136194 : Fin 149155) 166849
    Elkies28.K28R076.datum084.translatedRoot Elkies28.K28R076.datum085.translatedRoot Elkies28.K28R076.datum086.translatedRoot
    Elkies28.K28R076.datum084.exponent Elkies28.K28R076.datum085.exponent Elkies28.K28R076.datum086.exponent
    Elkies28.K28R076.datum084.root Elkies28.K28R076.datum085.root Elkies28.K28R076.datum086.root
    15301 15302 15303
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum084 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum084 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum084 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum085 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum085 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum085 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum086 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum086 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum086 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15303, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136194) =
      [(15301, 2), (15302, 2), (15303, 2)])

/-- Fully split scalar CSR row 136195, above 166909. -/
theorem row_136195 : ordinaryPi (FullData.A.row (136195 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 166909) := ⟨Elkies28.K28R076.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136195 : Fin 149155) 166909
    Elkies28.K28R076.datum091.translatedRoot Elkies28.K28R076.datum092.translatedRoot Elkies28.K28R076.datum093.translatedRoot
    Elkies28.K28R076.datum091.exponent Elkies28.K28R076.datum092.exponent Elkies28.K28R076.datum093.exponent
    Elkies28.K28R076.datum091.root Elkies28.K28R076.datum092.root Elkies28.K28R076.datum093.root
    15308 15309 15310
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum091 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum091 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum091 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum092 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum092 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum092 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum093 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum093 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum093 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15310, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136195) =
      [(15308, 2), (15309, 2), (15310, 2)])

/-- Fully split scalar CSR row 136196, above 166987. -/
theorem row_136196 : ordinaryPi (FullData.A.row (136196 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 166987) := ⟨Elkies28.K28R076.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136196 : Fin 149155) 166987
    Elkies28.K28R076.datum098.translatedRoot Elkies28.K28R076.datum099.translatedRoot Elkies28.K28R076.datum100.translatedRoot
    Elkies28.K28R076.datum098.exponent Elkies28.K28R076.datum099.exponent Elkies28.K28R076.datum100.exponent
    Elkies28.K28R076.datum098.root Elkies28.K28R076.datum099.root Elkies28.K28R076.datum100.root
    15315 15316 15317
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum098 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum098 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum098 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum099 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum099 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum099 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum100 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum100 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum100 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15317, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136196) =
      [(15315, 2), (15316, 2), (15317, 2)])

/-- Fully split scalar CSR row 136197, above 167051. -/
theorem row_136197 : ordinaryPi (FullData.A.row (136197 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 167051) := ⟨Elkies28.K28R076.datum104.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136197 : Fin 149155) 167051
    Elkies28.K28R076.datum104.translatedRoot Elkies28.K28R076.datum105.translatedRoot Elkies28.K28R076.datum106.translatedRoot
    Elkies28.K28R076.datum104.exponent Elkies28.K28R076.datum105.exponent Elkies28.K28R076.datum106.exponent
    Elkies28.K28R076.datum104.root Elkies28.K28R076.datum105.root Elkies28.K28R076.datum106.root
    15321 15322 15323
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum104 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum104 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum104 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum105 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum105 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum105 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum106 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum106 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum106 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15323, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136197) =
      [(15321, 2), (15322, 2), (15323, 2)])

/-- Fully split scalar CSR row 136198, above 167077. -/
theorem row_136198 : ordinaryPi (FullData.A.row (136198 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 167077) := ⟨Elkies28.K28R076.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136198 : Fin 149155) 167077
    Elkies28.K28R076.datum107.translatedRoot Elkies28.K28R076.datum108.translatedRoot Elkies28.K28R076.datum109.translatedRoot
    Elkies28.K28R076.datum107.exponent Elkies28.K28R076.datum108.exponent Elkies28.K28R076.datum109.exponent
    Elkies28.K28R076.datum107.root Elkies28.K28R076.datum108.root Elkies28.K28R076.datum109.root
    15324 15325 15326
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum107 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum107 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum107 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15324, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum108 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum108 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum108 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum109 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum109 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum109 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15326, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136198) =
      [(15324, 2), (15325, 2), (15326, 2)])

/-- Fully split scalar CSR row 136199, above 167117. -/
theorem row_136199 : ordinaryPi (FullData.A.row (136199 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 167117) := ⟨Elkies28.K28R076.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136199 : Fin 149155) 167117
    Elkies28.K28R076.datum111.translatedRoot Elkies28.K28R076.datum112.translatedRoot Elkies28.K28R076.datum113.translatedRoot
    Elkies28.K28R076.datum111.exponent Elkies28.K28R076.datum112.exponent Elkies28.K28R076.datum113.exponent
    Elkies28.K28R076.datum111.root Elkies28.K28R076.datum112.root Elkies28.K28R076.datum113.root
    15328 15329 15330
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum111 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum111 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum111 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum112 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum112 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum112 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum113 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum113 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum113 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15330, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136199) =
      [(15328, 2), (15329, 2), (15330, 2)])

/-- Fully split scalar CSR row 136200, above 167317. -/
theorem row_136200 : ordinaryPi (FullData.A.row (136200 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 167317) := ⟨Elkies28.K28R076.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136200 : Fin 149155) 167317
    Elkies28.K28R076.datum126.translatedRoot Elkies28.K28R076.datum127.translatedRoot Elkies28.K28R076.datum128.translatedRoot
    Elkies28.K28R076.datum126.exponent Elkies28.K28R076.datum127.exponent Elkies28.K28R076.datum128.exponent
    Elkies28.K28R076.datum126.root Elkies28.K28R076.datum127.root Elkies28.K28R076.datum128.root
    15343 15344 15345
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum126 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum126 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum126 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum127 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum127 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum127 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15344, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum128 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum128 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum128 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15345, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136200) =
      [(15343, 2), (15344, 2), (15345, 2)])

/-- Fully split scalar CSR row 136201, above 167329. -/
theorem row_136201 : ordinaryPi (FullData.A.row (136201 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 167329) := ⟨Elkies28.K28R076.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136201 : Fin 149155) 167329
    Elkies28.K28R076.datum129.translatedRoot Elkies28.K28R076.datum130.translatedRoot Elkies28.K28R076.datum131.translatedRoot
    Elkies28.K28R076.datum129.exponent Elkies28.K28R076.datum130.exponent Elkies28.K28R076.datum131.exponent
    Elkies28.K28R076.datum129.root Elkies28.K28R076.datum130.root Elkies28.K28R076.datum131.root
    15346 15347 15348
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum129 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum129 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum129 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum130 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum130 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum130 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum131 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum131 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum131 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15348, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136201) =
      [(15346, 2), (15347, 2), (15348, 2)])

/-- Fully split scalar CSR row 136202, above 167341. -/
theorem row_136202 : ordinaryPi (FullData.A.row (136202 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 167341) := ⟨Elkies28.K28R076.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136202 : Fin 149155) 167341
    Elkies28.K28R076.datum133.translatedRoot Elkies28.K28R076.datum134.translatedRoot Elkies28.K28R076.datum135.translatedRoot
    Elkies28.K28R076.datum133.exponent Elkies28.K28R076.datum134.exponent Elkies28.K28R076.datum135.exponent
    Elkies28.K28R076.datum133.root Elkies28.K28R076.datum134.root Elkies28.K28R076.datum135.root
    15350 15351 15352
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum133 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum133 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum133 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum134 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum134 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum134 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum135 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum135 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum135 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15352, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136202) =
      [(15350, 2), (15351, 2), (15352, 2)])

/-- Fully split scalar CSR row 136203, above 167381. -/
theorem row_136203 : ordinaryPi (FullData.A.row (136203 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 167381) := ⟨Elkies28.K28R076.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136203 : Fin 149155) 167381
    Elkies28.K28R076.datum136.translatedRoot Elkies28.K28R076.datum137.translatedRoot Elkies28.K28R076.datum138.translatedRoot
    Elkies28.K28R076.datum136.exponent Elkies28.K28R076.datum137.exponent Elkies28.K28R076.datum138.exponent
    Elkies28.K28R076.datum136.root Elkies28.K28R076.datum137.root Elkies28.K28R076.datum138.root
    15353 15354 15355
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum136 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum136 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum136 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum137 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum137 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum137 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum138 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum138 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum138 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15355, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136203) =
      [(15353, 2), (15354, 2), (15355, 2)])

/-- Fully split scalar CSR row 136204, above 167449. -/
theorem row_136204 : ordinaryPi (FullData.A.row (136204 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 167449) := ⟨Elkies28.K28R076.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136204 : Fin 149155) 167449
    Elkies28.K28R076.datum144.translatedRoot Elkies28.K28R076.datum145.translatedRoot Elkies28.K28R076.datum146.translatedRoot
    Elkies28.K28R076.datum144.exponent Elkies28.K28R076.datum145.exponent Elkies28.K28R076.datum146.exponent
    Elkies28.K28R076.datum144.root Elkies28.K28R076.datum145.root Elkies28.K28R076.datum146.root
    15361 15362 15363
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum144 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum144 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum144 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum145 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum145 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum145 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum146 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum146 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum146 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15363, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136204) =
      [(15361, 2), (15362, 2), (15363, 2)])

/-- Fully split scalar CSR row 136205, above 167491. -/
theorem row_136205 : ordinaryPi (FullData.A.row (136205 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 167491) := ⟨Elkies28.K28R076.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136205 : Fin 149155) 167491
    Elkies28.K28R076.datum149.translatedRoot Elkies28.K28R076.datum150.translatedRoot Elkies28.K28R076.datum151.translatedRoot
    Elkies28.K28R076.datum149.exponent Elkies28.K28R076.datum150.exponent Elkies28.K28R076.datum151.exponent
    Elkies28.K28R076.datum149.root Elkies28.K28R076.datum150.root Elkies28.K28R076.datum151.root
    15366 15367 15368
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum149 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum149 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum149 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15366, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum150 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum150 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum150 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15367, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum151 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum151 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum151 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15368, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136205) =
      [(15366, 2), (15367, 2), (15368, 2)])

/-- Fully split scalar CSR row 136206, above 167593. -/
theorem row_136206 : ordinaryPi (FullData.A.row (136206 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 167593) := ⟨Elkies28.K28R076.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136206 : Fin 149155) 167593
    Elkies28.K28R076.datum155.translatedRoot Elkies28.K28R076.datum156.translatedRoot Elkies28.K28R076.datum157.translatedRoot
    Elkies28.K28R076.datum155.exponent Elkies28.K28R076.datum156.exponent Elkies28.K28R076.datum157.exponent
    Elkies28.K28R076.datum155.root Elkies28.K28R076.datum156.root Elkies28.K28R076.datum157.root
    15372 15373 15374
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum155 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum155 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum155 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum156 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum156 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum156 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum157 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum157 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum157 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15374, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136206) =
      [(15372, 2), (15373, 2), (15374, 2)])

/-- Fully split scalar CSR row 136207, above 167627. -/
theorem row_136207 : ordinaryPi (FullData.A.row (136207 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 167627) := ⟨Elkies28.K28R076.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136207 : Fin 149155) 167627
    Elkies28.K28R076.datum161.translatedRoot Elkies28.K28R076.datum162.translatedRoot Elkies28.K28R076.datum163.translatedRoot
    Elkies28.K28R076.datum161.exponent Elkies28.K28R076.datum162.exponent Elkies28.K28R076.datum163.exponent
    Elkies28.K28R076.datum161.root Elkies28.K28R076.datum162.root Elkies28.K28R076.datum163.root
    15378 15379 15380
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum161 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum161 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum161 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum162 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum162 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum162 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum163 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum163 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum163 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15380, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136207) =
      [(15378, 2), (15379, 2), (15380, 2)])

/-- Fully split scalar CSR row 136208, above 167641. -/
theorem row_136208 : ordinaryPi (FullData.A.row (136208 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 167641) := ⟨Elkies28.K28R076.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136208 : Fin 149155) 167641
    Elkies28.K28R076.datum164.translatedRoot Elkies28.K28R076.datum165.translatedRoot Elkies28.K28R076.datum166.translatedRoot
    Elkies28.K28R076.datum164.exponent Elkies28.K28R076.datum165.exponent Elkies28.K28R076.datum166.exponent
    Elkies28.K28R076.datum164.root Elkies28.K28R076.datum165.root Elkies28.K28R076.datum166.root
    15381 15382 15383
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum164 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum164 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum164 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum165 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum165 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum165 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum166 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum166 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum166 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15383, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136208) =
      [(15381, 2), (15382, 2), (15383, 2)])

/-- Fully split scalar CSR row 136209, above 167747. -/
theorem row_136209 : ordinaryPi (FullData.A.row (136209 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 167747) := ⟨Elkies28.K28R076.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136209 : Fin 149155) 167747
    Elkies28.K28R076.datum168.translatedRoot Elkies28.K28R076.datum169.translatedRoot Elkies28.K28R076.datum170.translatedRoot
    Elkies28.K28R076.datum168.exponent Elkies28.K28R076.datum169.exponent Elkies28.K28R076.datum170.exponent
    Elkies28.K28R076.datum168.root Elkies28.K28R076.datum169.root Elkies28.K28R076.datum170.root
    15385 15386 15387
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum168 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum168 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum168 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum169 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum169 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum169 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum170 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum170 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum170 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15387, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136209) =
      [(15385, 2), (15386, 2), (15387, 2)])

/-- Fully split scalar CSR row 136210, above 167863. -/
theorem row_136210 : ordinaryPi (FullData.A.row (136210 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 167863) := ⟨Elkies28.K28R076.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136210 : Fin 149155) 167863
    Elkies28.K28R076.datum177.translatedRoot Elkies28.K28R076.datum178.translatedRoot Elkies28.K28R076.datum179.translatedRoot
    Elkies28.K28R076.datum177.exponent Elkies28.K28R076.datum178.exponent Elkies28.K28R076.datum179.exponent
    Elkies28.K28R076.datum177.root Elkies28.K28R076.datum178.root Elkies28.K28R076.datum179.root
    15394 15395 15396
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum177 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum177 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum177 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum178 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum178 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum178 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum179 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum179 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum179 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15396, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136210) =
      [(15394, 2), (15395, 2), (15396, 2)])

/-- Fully split scalar CSR row 136211, above 167873. -/
theorem row_136211 : ordinaryPi (FullData.A.row (136211 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 167873) := ⟨Elkies28.K28R076.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136211 : Fin 149155) 167873
    Elkies28.K28R076.datum180.translatedRoot Elkies28.K28R076.datum181.translatedRoot Elkies28.K28R076.datum182.translatedRoot
    Elkies28.K28R076.datum180.exponent Elkies28.K28R076.datum181.exponent Elkies28.K28R076.datum182.exponent
    Elkies28.K28R076.datum180.root Elkies28.K28R076.datum181.root Elkies28.K28R076.datum182.root
    15397 15398 15399
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum180 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum180 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum180 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum181 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum181 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum181 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum182 ∈ Elkies28.K28C076.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum182 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum182 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15399, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136211) =
      [(15397, 2), (15398, 2), (15399, 2)])

/-- Fully split scalar CSR row 136212, above 167879. -/
theorem row_136212 : ordinaryPi (FullData.A.row (136212 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 167879) := ⟨Elkies28.K28R076.datum183.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136212 : Fin 149155) 167879
    Elkies28.K28R076.datum183.translatedRoot Elkies28.K28R076.datum184.translatedRoot Elkies28.K28R076.datum185.translatedRoot
    Elkies28.K28R076.datum183.exponent Elkies28.K28R076.datum184.exponent Elkies28.K28R076.datum185.exponent
    Elkies28.K28R076.datum183.root Elkies28.K28R076.datum184.root Elkies28.K28R076.datum185.root
    15400 15401 15402
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum183 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum183 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum183 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum184 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum184 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum184 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum185 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum185 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum185 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15402, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136212) =
      [(15400, 2), (15401, 2), (15402, 2)])

/-- Fully split scalar CSR row 136213, above 167971. -/
theorem row_136213 : ordinaryPi (FullData.A.row (136213 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 167971) := ⟨Elkies28.K28R076.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136213 : Fin 149155) 167971
    Elkies28.K28R076.datum188.translatedRoot Elkies28.K28R076.datum189.translatedRoot Elkies28.K28R076.datum190.translatedRoot
    Elkies28.K28R076.datum188.exponent Elkies28.K28R076.datum189.exponent Elkies28.K28R076.datum190.exponent
    Elkies28.K28R076.datum188.root Elkies28.K28R076.datum189.root Elkies28.K28R076.datum190.root
    15405 15406 15407
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum188 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum188 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum188 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum189 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum189 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum189 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum190 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum190 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum190 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15407, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136213) =
      [(15405, 2), (15406, 2), (15407, 2)])

/-- Fully split scalar CSR row 136214, above 168023. -/
theorem row_136214 : ordinaryPi (FullData.A.row (136214 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 168023) := ⟨Elkies28.K28R076.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136214 : Fin 149155) 168023
    Elkies28.K28R076.datum192.translatedRoot Elkies28.K28R076.datum193.translatedRoot Elkies28.K28R076.datum194.translatedRoot
    Elkies28.K28R076.datum192.exponent Elkies28.K28R076.datum193.exponent Elkies28.K28R076.datum194.exponent
    Elkies28.K28R076.datum192.root Elkies28.K28R076.datum193.root Elkies28.K28R076.datum194.root
    15409 15410 15411
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum192 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum192 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum192 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum193 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum193 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum193 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum194 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum194 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum194 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15411, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136214) =
      [(15409, 2), (15410, 2), (15411, 2)])

/-- Fully split scalar CSR row 136215, above 168151. -/
theorem row_136215 : ordinaryPi (FullData.A.row (136215 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 168151) := ⟨Elkies28.K28R077.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136215 : Fin 149155) 168151
    Elkies28.K28R077.datum001.translatedRoot Elkies28.K28R077.datum002.translatedRoot Elkies28.K28R077.datum003.translatedRoot
    Elkies28.K28R077.datum001.exponent Elkies28.K28R077.datum002.exponent Elkies28.K28R077.datum003.exponent
    Elkies28.K28R077.datum001.root Elkies28.K28R077.datum002.root Elkies28.K28R077.datum003.root
    15418 15419 15420
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum001 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum001 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum001 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum002 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum002 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum002 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum003 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum003 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum003 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15420, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136215) =
      [(15418, 2), (15419, 2), (15420, 2)])

/-- Fully split scalar CSR row 136216, above 168227. -/
theorem row_136216 : ordinaryPi (FullData.A.row (136216 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 168227) := ⟨Elkies28.K28R077.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136216 : Fin 149155) 168227
    Elkies28.K28R077.datum007.translatedRoot Elkies28.K28R077.datum008.translatedRoot Elkies28.K28R077.datum009.translatedRoot
    Elkies28.K28R077.datum007.exponent Elkies28.K28R077.datum008.exponent Elkies28.K28R077.datum009.exponent
    Elkies28.K28R077.datum007.root Elkies28.K28R077.datum008.root Elkies28.K28R077.datum009.root
    15424 15425 15426
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum007 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum007 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum007 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum008 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum008 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum008 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum009 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum009 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum009 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15426, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136216) =
      [(15424, 2), (15425, 2), (15426, 2)])

/-- Fully split scalar CSR row 136217, above 168253. -/
theorem row_136217 : ordinaryPi (FullData.A.row (136217 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 168253) := ⟨Elkies28.K28R077.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136217 : Fin 149155) 168253
    Elkies28.K28R077.datum011.translatedRoot Elkies28.K28R077.datum012.translatedRoot Elkies28.K28R077.datum013.translatedRoot
    Elkies28.K28R077.datum011.exponent Elkies28.K28R077.datum012.exponent Elkies28.K28R077.datum013.exponent
    Elkies28.K28R077.datum011.root Elkies28.K28R077.datum012.root Elkies28.K28R077.datum013.root
    15428 15429 15430
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum011 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum011 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum011 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum012 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum012 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum012 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum013 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum013 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum013 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15430, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136217) =
      [(15428, 2), (15429, 2), (15430, 2)])

/-- Fully split scalar CSR row 136218, above 168263. -/
theorem row_136218 : ordinaryPi (FullData.A.row (136218 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 168263) := ⟨Elkies28.K28R077.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136218 : Fin 149155) 168263
    Elkies28.K28R077.datum014.translatedRoot Elkies28.K28R077.datum015.translatedRoot Elkies28.K28R077.datum016.translatedRoot
    Elkies28.K28R077.datum014.exponent Elkies28.K28R077.datum015.exponent Elkies28.K28R077.datum016.exponent
    Elkies28.K28R077.datum014.root Elkies28.K28R077.datum015.root Elkies28.K28R077.datum016.root
    15431 15432 15433
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum014 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum014 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum014 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum015 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum015 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum015 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum016 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum016 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum016 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15433, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136218) =
      [(15431, 2), (15432, 2), (15433, 2)])

/-- Fully split scalar CSR row 136219, above 168331. -/
theorem row_136219 : ordinaryPi (FullData.A.row (136219 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 168331) := ⟨Elkies28.K28R077.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136219 : Fin 149155) 168331
    Elkies28.K28R077.datum020.translatedRoot Elkies28.K28R077.datum021.translatedRoot Elkies28.K28R077.datum022.translatedRoot
    Elkies28.K28R077.datum020.exponent Elkies28.K28R077.datum021.exponent Elkies28.K28R077.datum022.exponent
    Elkies28.K28R077.datum020.root Elkies28.K28R077.datum021.root Elkies28.K28R077.datum022.root
    15437 15438 15439
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum020 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum020 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum020 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum021 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum021 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum021 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15438, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum022 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum022 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum022 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15439, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136219) =
      [(15437, 2), (15438, 2), (15439, 2)])

/-- Fully split scalar CSR row 136220, above 168347. -/
theorem row_136220 : ordinaryPi (FullData.A.row (136220 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 168347) := ⟨Elkies28.K28R077.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136220 : Fin 149155) 168347
    Elkies28.K28R077.datum023.translatedRoot Elkies28.K28R077.datum024.translatedRoot Elkies28.K28R077.datum025.translatedRoot
    Elkies28.K28R077.datum023.exponent Elkies28.K28R077.datum024.exponent Elkies28.K28R077.datum025.exponent
    Elkies28.K28R077.datum023.root Elkies28.K28R077.datum024.root Elkies28.K28R077.datum025.root
    15440 15441 15442
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum023 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum023 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum023 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum024 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum024 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum024 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum025 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum025 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum025 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15442, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136220) =
      [(15440, 2), (15441, 2), (15442, 2)])

/-- Fully split scalar CSR row 136221, above 168433. -/
theorem row_136221 : ordinaryPi (FullData.A.row (136221 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 168433) := ⟨Elkies28.K28R077.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136221 : Fin 149155) 168433
    Elkies28.K28R077.datum028.translatedRoot Elkies28.K28R077.datum029.translatedRoot Elkies28.K28R077.datum030.translatedRoot
    Elkies28.K28R077.datum028.exponent Elkies28.K28R077.datum029.exponent Elkies28.K28R077.datum030.exponent
    Elkies28.K28R077.datum028.root Elkies28.K28R077.datum029.root Elkies28.K28R077.datum030.root
    15445 15446 15447
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum028 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum028 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum028 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum029 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum029 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum029 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum030 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum030 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum030 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15447, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136221) =
      [(15445, 2), (15446, 2), (15447, 2)])

/-- Fully split scalar CSR row 136222, above 168449. -/
theorem row_136222 : ordinaryPi (FullData.A.row (136222 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 168449) := ⟨Elkies28.K28R077.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136222 : Fin 149155) 168449
    Elkies28.K28R077.datum031.translatedRoot Elkies28.K28R077.datum032.translatedRoot Elkies28.K28R077.datum033.translatedRoot
    Elkies28.K28R077.datum031.exponent Elkies28.K28R077.datum032.exponent Elkies28.K28R077.datum033.exponent
    Elkies28.K28R077.datum031.root Elkies28.K28R077.datum032.root Elkies28.K28R077.datum033.root
    15448 15449 15450
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum031 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum031 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum031 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum032 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum032 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum033 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum033 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum033 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15450, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136222) =
      [(15448, 2), (15449, 2), (15450, 2)])

/-- Fully split scalar CSR row 136223, above 168457. -/
theorem row_136223 : ordinaryPi (FullData.A.row (136223 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 168457) := ⟨Elkies28.K28R077.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136223 : Fin 149155) 168457
    Elkies28.K28R077.datum035.translatedRoot Elkies28.K28R077.datum036.translatedRoot Elkies28.K28R077.datum037.translatedRoot
    Elkies28.K28R077.datum035.exponent Elkies28.K28R077.datum036.exponent Elkies28.K28R077.datum037.exponent
    Elkies28.K28R077.datum035.root Elkies28.K28R077.datum036.root Elkies28.K28R077.datum037.root
    15452 15453 15454
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum035 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum035 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum035 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum036 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum036 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum036 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum037 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum037 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum037 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15454, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136223) =
      [(15452, 2), (15453, 2), (15454, 2)])

/-- Fully split scalar CSR row 136224, above 168491. -/
theorem row_136224 : ordinaryPi (FullData.A.row (136224 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 168491) := ⟨Elkies28.K28R077.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136224 : Fin 149155) 168491
    Elkies28.K28R077.datum039.translatedRoot Elkies28.K28R077.datum040.translatedRoot Elkies28.K28R077.datum041.translatedRoot
    Elkies28.K28R077.datum039.exponent Elkies28.K28R077.datum040.exponent Elkies28.K28R077.datum041.exponent
    Elkies28.K28R077.datum039.root Elkies28.K28R077.datum040.root Elkies28.K28R077.datum041.root
    15456 15457 15458
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum039 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum039 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum039 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum040 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum040 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum040 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum041 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum041 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum041 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15458, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136224) =
      [(15456, 2), (15457, 2), (15458, 2)])

/-- Fully split scalar CSR row 136225, above 168499. -/
theorem row_136225 : ordinaryPi (FullData.A.row (136225 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 168499) := ⟨Elkies28.K28R077.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136225 : Fin 149155) 168499
    Elkies28.K28R077.datum042.translatedRoot Elkies28.K28R077.datum043.translatedRoot Elkies28.K28R077.datum044.translatedRoot
    Elkies28.K28R077.datum042.exponent Elkies28.K28R077.datum043.exponent Elkies28.K28R077.datum044.exponent
    Elkies28.K28R077.datum042.root Elkies28.K28R077.datum043.root Elkies28.K28R077.datum044.root
    15459 15460 15461
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum042 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum042 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum042 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum043 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum043 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum043 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum044 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum044 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum044 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15461, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136225) =
      [(15459, 2), (15460, 2), (15461, 2)])

/-- Fully split scalar CSR row 136226, above 168769. -/
theorem row_136226 : ordinaryPi (FullData.A.row (136226 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 168769) := ⟨Elkies28.K28R077.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136226 : Fin 149155) 168769
    Elkies28.K28R077.datum058.translatedRoot Elkies28.K28R077.datum059.translatedRoot Elkies28.K28R077.datum060.translatedRoot
    Elkies28.K28R077.datum058.exponent Elkies28.K28R077.datum059.exponent Elkies28.K28R077.datum060.exponent
    Elkies28.K28R077.datum058.root Elkies28.K28R077.datum059.root Elkies28.K28R077.datum060.root
    15475 15476 15477
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum058 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum058 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum058 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum059 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum059 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum059 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum060 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum060 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum060 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15477, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136226) =
      [(15475, 2), (15476, 2), (15477, 2)])

/-- Fully split scalar CSR row 136227, above 168887. -/
theorem row_136227 : ordinaryPi (FullData.A.row (136227 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 168887) := ⟨Elkies28.K28R077.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136227 : Fin 149155) 168887
    Elkies28.K28R077.datum064.translatedRoot Elkies28.K28R077.datum065.translatedRoot Elkies28.K28R077.datum066.translatedRoot
    Elkies28.K28R077.datum064.exponent Elkies28.K28R077.datum065.exponent Elkies28.K28R077.datum066.exponent
    Elkies28.K28R077.datum064.root Elkies28.K28R077.datum065.root Elkies28.K28R077.datum066.root
    15481 15482 15483
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum064 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum064 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum064 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum065 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum065 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum065 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum066 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum066 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum066 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15483, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136227) =
      [(15481, 2), (15482, 2), (15483, 2)])

/-- Fully split scalar CSR row 136228, above 168901. -/
theorem row_136228 : ordinaryPi (FullData.A.row (136228 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 168901) := ⟨Elkies28.K28R077.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136228 : Fin 149155) 168901
    Elkies28.K28R077.datum068.translatedRoot Elkies28.K28R077.datum069.translatedRoot Elkies28.K28R077.datum070.translatedRoot
    Elkies28.K28R077.datum068.exponent Elkies28.K28R077.datum069.exponent Elkies28.K28R077.datum070.exponent
    Elkies28.K28R077.datum068.root Elkies28.K28R077.datum069.root Elkies28.K28R077.datum070.root
    15485 15486 15487
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum068 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum068 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum068 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum069 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum069 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum069 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum070 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum070 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum070 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15487, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136228) =
      [(15485, 2), (15486, 2), (15487, 2)])

/-- Fully split scalar CSR row 136229, above 168937. -/
theorem row_136229 : ordinaryPi (FullData.A.row (136229 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 168937) := ⟨Elkies28.K28R077.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136229 : Fin 149155) 168937
    Elkies28.K28R077.datum072.translatedRoot Elkies28.K28R077.datum073.translatedRoot Elkies28.K28R077.datum074.translatedRoot
    Elkies28.K28R077.datum072.exponent Elkies28.K28R077.datum073.exponent Elkies28.K28R077.datum074.exponent
    Elkies28.K28R077.datum072.root Elkies28.K28R077.datum073.root Elkies28.K28R077.datum074.root
    15489 15490 15491
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum072 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum072 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum072 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum073 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum073 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum073 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15490, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum074 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum074 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum074 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15491, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136229) =
      [(15489, 2), (15490, 2), (15491, 2)])

/-- Fully split scalar CSR row 136230, above 168977. -/
theorem row_136230 : ordinaryPi (FullData.A.row (136230 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 168977) := ⟨Elkies28.K28R077.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136230 : Fin 149155) 168977
    Elkies28.K28R077.datum076.translatedRoot Elkies28.K28R077.datum077.translatedRoot Elkies28.K28R077.datum078.translatedRoot
    Elkies28.K28R077.datum076.exponent Elkies28.K28R077.datum077.exponent Elkies28.K28R077.datum078.exponent
    Elkies28.K28R077.datum076.root Elkies28.K28R077.datum077.root Elkies28.K28R077.datum078.root
    15493 15494 15495
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum076 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum076 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum076 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15493, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum077 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum077 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum077 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum078 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum078 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum078 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15495, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136230) =
      [(15493, 2), (15494, 2), (15495, 2)])

/-- Fully split scalar CSR row 136231, above 169079. -/
theorem row_136231 : ordinaryPi (FullData.A.row (136231 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 169079) := ⟨Elkies28.K28R077.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136231 : Fin 149155) 169079
    Elkies28.K28R077.datum081.translatedRoot Elkies28.K28R077.datum082.translatedRoot Elkies28.K28R077.datum083.translatedRoot
    Elkies28.K28R077.datum081.exponent Elkies28.K28R077.datum082.exponent Elkies28.K28R077.datum083.exponent
    Elkies28.K28R077.datum081.root Elkies28.K28R077.datum082.root Elkies28.K28R077.datum083.root
    15498 15499 15500
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum081 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum081 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum081 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum082 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum082 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum082 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum083 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum083 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum083 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15500, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136231) =
      [(15498, 2), (15499, 2), (15500, 2)])

/-- Fully split scalar CSR row 136232, above 169151. -/
theorem row_136232 : ordinaryPi (FullData.A.row (136232 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 169151) := ⟨Elkies28.K28R077.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136232 : Fin 149155) 169151
    Elkies28.K28R077.datum085.translatedRoot Elkies28.K28R077.datum086.translatedRoot Elkies28.K28R077.datum087.translatedRoot
    Elkies28.K28R077.datum085.exponent Elkies28.K28R077.datum086.exponent Elkies28.K28R077.datum087.exponent
    Elkies28.K28R077.datum085.root Elkies28.K28R077.datum086.root Elkies28.K28R077.datum087.root
    15502 15503 15504
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum085 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum085 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum085 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum086 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum086 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum086 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum087 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum087 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum087 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15504, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136232) =
      [(15502, 2), (15503, 2), (15504, 2)])

/-- Fully split scalar CSR row 136233, above 169199. -/
theorem row_136233 : ordinaryPi (FullData.A.row (136233 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 169199) := ⟨Elkies28.K28R077.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136233 : Fin 149155) 169199
    Elkies28.K28R077.datum090.translatedRoot Elkies28.K28R077.datum091.translatedRoot Elkies28.K28R077.datum092.translatedRoot
    Elkies28.K28R077.datum090.exponent Elkies28.K28R077.datum091.exponent Elkies28.K28R077.datum092.exponent
    Elkies28.K28R077.datum090.root Elkies28.K28R077.datum091.root Elkies28.K28R077.datum092.root
    15507 15508 15509
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum090 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum090 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum090 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum091 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum091 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum091 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum092 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum092 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum092 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15509, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136233) =
      [(15507, 2), (15508, 2), (15509, 2)])

/-- Fully split scalar CSR row 136234, above 169219. -/
theorem row_136234 : ordinaryPi (FullData.A.row (136234 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 169219) := ⟨Elkies28.K28R077.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136234 : Fin 149155) 169219
    Elkies28.K28R077.datum094.translatedRoot Elkies28.K28R077.datum095.translatedRoot Elkies28.K28R077.datum096.translatedRoot
    Elkies28.K28R077.datum094.exponent Elkies28.K28R077.datum095.exponent Elkies28.K28R077.datum096.exponent
    Elkies28.K28R077.datum094.root Elkies28.K28R077.datum095.root Elkies28.K28R077.datum096.root
    15511 15512 15513
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum094 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum094 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum094 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum095 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum095 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum095 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum096 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum096 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum096 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15513, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136234) =
      [(15511, 2), (15512, 2), (15513, 2)])

/-- Fully split scalar CSR row 136235, above 169243. -/
theorem row_136235 : ordinaryPi (FullData.A.row (136235 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 169243) := ⟨Elkies28.K28R077.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136235 : Fin 149155) 169243
    Elkies28.K28R077.datum098.translatedRoot Elkies28.K28R077.datum099.translatedRoot Elkies28.K28R077.datum100.translatedRoot
    Elkies28.K28R077.datum098.exponent Elkies28.K28R077.datum099.exponent Elkies28.K28R077.datum100.exponent
    Elkies28.K28R077.datum098.root Elkies28.K28R077.datum099.root Elkies28.K28R077.datum100.root
    15515 15516 15517
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum098 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum098 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum098 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum099 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum099 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum099 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum100 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum100 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum100 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15517, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136235) =
      [(15515, 2), (15516, 2), (15517, 2)])

/-- Fully split scalar CSR row 136236, above 169259. -/
theorem row_136236 : ordinaryPi (FullData.A.row (136236 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 169259) := ⟨Elkies28.K28R077.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136236 : Fin 149155) 169259
    Elkies28.K28R077.datum102.translatedRoot Elkies28.K28R077.datum103.translatedRoot Elkies28.K28R077.datum104.translatedRoot
    Elkies28.K28R077.datum102.exponent Elkies28.K28R077.datum103.exponent Elkies28.K28R077.datum104.exponent
    Elkies28.K28R077.datum102.root Elkies28.K28R077.datum103.root Elkies28.K28R077.datum104.root
    15519 15520 15521
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum102 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum102 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum102 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15519, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum103 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum103 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum103 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum104 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum104 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum104 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15521, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136236) =
      [(15519, 2), (15520, 2), (15521, 2)])

/-- Fully split scalar CSR row 136237, above 169313. -/
theorem row_136237 : ordinaryPi (FullData.A.row (136237 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 169313) := ⟨Elkies28.K28R077.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136237 : Fin 149155) 169313
    Elkies28.K28R077.datum106.translatedRoot Elkies28.K28R077.datum107.translatedRoot Elkies28.K28R077.datum108.translatedRoot
    Elkies28.K28R077.datum106.exponent Elkies28.K28R077.datum107.exponent Elkies28.K28R077.datum108.exponent
    Elkies28.K28R077.datum106.root Elkies28.K28R077.datum107.root Elkies28.K28R077.datum108.root
    15523 15524 15525
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum106 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum106 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum106 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum107 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum107 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum107 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum108 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum108 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum108 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15525, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136237) =
      [(15523, 2), (15524, 2), (15525, 2)])

/-- Fully split scalar CSR row 136238, above 169319. -/
theorem row_136238 : ordinaryPi (FullData.A.row (136238 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 169319) := ⟨Elkies28.K28R077.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136238 : Fin 149155) 169319
    Elkies28.K28R077.datum109.translatedRoot Elkies28.K28R077.datum110.translatedRoot Elkies28.K28R077.datum111.translatedRoot
    Elkies28.K28R077.datum109.exponent Elkies28.K28R077.datum110.exponent Elkies28.K28R077.datum111.exponent
    Elkies28.K28R077.datum109.root Elkies28.K28R077.datum110.root Elkies28.K28R077.datum111.root
    15526 15527 15528
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum109 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum109 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum109 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum110 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum110 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum110 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum111 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum111 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum111 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15528, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136238) =
      [(15526, 2), (15527, 2), (15528, 2)])

/-- Fully split scalar CSR row 136239, above 169457. -/
theorem row_136239 : ordinaryPi (FullData.A.row (136239 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 169457) := ⟨Elkies28.K28R077.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136239 : Fin 149155) 169457
    Elkies28.K28R077.datum115.translatedRoot Elkies28.K28R077.datum116.translatedRoot Elkies28.K28R077.datum117.translatedRoot
    Elkies28.K28R077.datum115.exponent Elkies28.K28R077.datum116.exponent Elkies28.K28R077.datum117.exponent
    Elkies28.K28R077.datum115.root Elkies28.K28R077.datum116.root Elkies28.K28R077.datum117.root
    15532 15533 15534
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum115 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum115 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum115 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum116 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum116 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum116 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum117 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum117 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum117 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15534, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136239) =
      [(15532, 2), (15533, 2), (15534, 2)])

/-- Fully split scalar CSR row 136240, above 169583. -/
theorem row_136240 : ordinaryPi (FullData.A.row (136240 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 169583) := ⟨Elkies28.K28R077.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136240 : Fin 149155) 169583
    Elkies28.K28R077.datum126.translatedRoot Elkies28.K28R077.datum127.translatedRoot Elkies28.K28R077.datum128.translatedRoot
    Elkies28.K28R077.datum126.exponent Elkies28.K28R077.datum127.exponent Elkies28.K28R077.datum128.exponent
    Elkies28.K28R077.datum126.root Elkies28.K28R077.datum127.root Elkies28.K28R077.datum128.root
    15543 15544 15545
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum126 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum126 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum126 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum127 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum127 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum127 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum128 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum128 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum128 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15545, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136240) =
      [(15543, 2), (15544, 2), (15545, 2)])

/-- Fully split scalar CSR row 136241, above 169633. -/
theorem row_136241 : ordinaryPi (FullData.A.row (136241 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 169633) := ⟨Elkies28.K28R077.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136241 : Fin 149155) 169633
    Elkies28.K28R077.datum129.translatedRoot Elkies28.K28R077.datum130.translatedRoot Elkies28.K28R077.datum131.translatedRoot
    Elkies28.K28R077.datum129.exponent Elkies28.K28R077.datum130.exponent Elkies28.K28R077.datum131.exponent
    Elkies28.K28R077.datum129.root Elkies28.K28R077.datum130.root Elkies28.K28R077.datum131.root
    15546 15547 15548
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum129 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum129 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum129 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum130 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum130 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum130 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum131 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum131 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum131 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15548, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136241) =
      [(15546, 2), (15547, 2), (15548, 2)])

/-- Fully split scalar CSR row 136242, above 169639. -/
theorem row_136242 : ordinaryPi (FullData.A.row (136242 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 169639) := ⟨Elkies28.K28R077.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136242 : Fin 149155) 169639
    Elkies28.K28R077.datum132.translatedRoot Elkies28.K28R077.datum133.translatedRoot Elkies28.K28R077.datum134.translatedRoot
    Elkies28.K28R077.datum132.exponent Elkies28.K28R077.datum133.exponent Elkies28.K28R077.datum134.exponent
    Elkies28.K28R077.datum132.root Elkies28.K28R077.datum133.root Elkies28.K28R077.datum134.root
    15549 15550 15551
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum132 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum132 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum132 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum133 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum133 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum133 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum134 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum134 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum134 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15551, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136242) =
      [(15549, 2), (15550, 2), (15551, 2)])

/-- Fully split scalar CSR row 136243, above 169709. -/
theorem row_136243 : ordinaryPi (FullData.A.row (136243 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 169709) := ⟨Elkies28.K28R077.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136243 : Fin 149155) 169709
    Elkies28.K28R077.datum140.translatedRoot Elkies28.K28R077.datum141.translatedRoot Elkies28.K28R077.datum142.translatedRoot
    Elkies28.K28R077.datum140.exponent Elkies28.K28R077.datum141.exponent Elkies28.K28R077.datum142.exponent
    Elkies28.K28R077.datum140.root Elkies28.K28R077.datum141.root Elkies28.K28R077.datum142.root
    15557 15558 15559
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum140 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum140 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum140 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum141 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum141 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum141 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum142 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum142 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum142 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15559, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136243) =
      [(15557, 2), (15558, 2), (15559, 2)])

/-- Fully split scalar CSR row 136244, above 169753. -/
theorem row_136244 : ordinaryPi (FullData.A.row (136244 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 169753) := ⟨Elkies28.K28R077.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136244 : Fin 149155) 169753
    Elkies28.K28R077.datum145.translatedRoot Elkies28.K28R077.datum146.translatedRoot Elkies28.K28R077.datum147.translatedRoot
    Elkies28.K28R077.datum145.exponent Elkies28.K28R077.datum146.exponent Elkies28.K28R077.datum147.exponent
    Elkies28.K28R077.datum145.root Elkies28.K28R077.datum146.root Elkies28.K28R077.datum147.root
    15562 15563 15564
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum145 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum145 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum145 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum146 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum146 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum146 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum147 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum147 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum147 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15564, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136244) =
      [(15562, 2), (15563, 2), (15564, 2)])

/-- Fully split scalar CSR row 136245, above 169789. -/
theorem row_136245 : ordinaryPi (FullData.A.row (136245 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 169789) := ⟨Elkies28.K28R077.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136245 : Fin 149155) 169789
    Elkies28.K28R077.datum150.translatedRoot Elkies28.K28R077.datum151.translatedRoot Elkies28.K28R077.datum152.translatedRoot
    Elkies28.K28R077.datum150.exponent Elkies28.K28R077.datum151.exponent Elkies28.K28R077.datum152.exponent
    Elkies28.K28R077.datum150.root Elkies28.K28R077.datum151.root Elkies28.K28R077.datum152.root
    15567 15568 15569
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum150 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum150 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum150 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum151 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum151 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum151 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum152 ∈ Elkies28.K28C077.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum152 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum152 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R077.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨15569, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136245) =
      [(15567, 2), (15568, 2), (15569, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
