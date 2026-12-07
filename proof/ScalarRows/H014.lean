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
/-- Fully split scalar CSR row 135046, above 84979. -/
theorem row_135046 : ordinaryPi (FullData.A.row (135046 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 84979) := ⟨Elkies28.K28R041.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135046 : Fin 149155) 84979
    Elkies28.K28R041.datum089.translatedRoot Elkies28.K28R041.datum090.translatedRoot Elkies28.K28R041.datum091.translatedRoot
    Elkies28.K28R041.datum089.exponent Elkies28.K28R041.datum090.exponent Elkies28.K28R041.datum091.exponent
    Elkies28.K28R041.datum089.root Elkies28.K28R041.datum090.root Elkies28.K28R041.datum091.root
    8306 8307 8308
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum089 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum089 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum090 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum090 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum091 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum091 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8308, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135046) =
      [(8306, 2), (8307, 2), (8308, 2)])

/-- Fully split scalar CSR row 135047, above 85037. -/
theorem row_135047 : ordinaryPi (FullData.A.row (135047 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 85037) := ⟨Elkies28.K28R041.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135047 : Fin 149155) 85037
    Elkies28.K28R041.datum093.translatedRoot Elkies28.K28R041.datum094.translatedRoot Elkies28.K28R041.datum095.translatedRoot
    Elkies28.K28R041.datum093.exponent Elkies28.K28R041.datum094.exponent Elkies28.K28R041.datum095.exponent
    Elkies28.K28R041.datum093.root Elkies28.K28R041.datum094.root Elkies28.K28R041.datum095.root
    8310 8311 8312
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum093 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum093 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum094 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum094 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8311, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum095 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum095 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8312, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135047) =
      [(8310, 2), (8311, 2), (8312, 2)])

/-- Fully split scalar CSR row 135048, above 85049. -/
theorem row_135048 : ordinaryPi (FullData.A.row (135048 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 85049) := ⟨Elkies28.K28R041.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135048 : Fin 149155) 85049
    Elkies28.K28R041.datum096.translatedRoot Elkies28.K28R041.datum097.translatedRoot Elkies28.K28R041.datum098.translatedRoot
    Elkies28.K28R041.datum096.exponent Elkies28.K28R041.datum097.exponent Elkies28.K28R041.datum098.exponent
    Elkies28.K28R041.datum096.root Elkies28.K28R041.datum097.root Elkies28.K28R041.datum098.root
    8313 8314 8315
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum096 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum096 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum097 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum097 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum098 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum098 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8315, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135048) =
      [(8313, 2), (8314, 2), (8315, 2)])

/-- Fully split scalar CSR row 135049, above 85103. -/
theorem row_135049 : ordinaryPi (FullData.A.row (135049 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 85103) := ⟨Elkies28.K28R041.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135049 : Fin 149155) 85103
    Elkies28.K28R041.datum103.translatedRoot Elkies28.K28R041.datum104.translatedRoot Elkies28.K28R041.datum105.translatedRoot
    Elkies28.K28R041.datum103.exponent Elkies28.K28R041.datum104.exponent Elkies28.K28R041.datum105.exponent
    Elkies28.K28R041.datum103.root Elkies28.K28R041.datum104.root Elkies28.K28R041.datum105.root
    8320 8321 8322
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum103 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum103 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum103 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum104 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum104 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum104 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum105 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum105 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum105 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8322, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135049) =
      [(8320, 2), (8321, 2), (8322, 2)])

/-- Fully split scalar CSR row 135050, above 85109. -/
theorem row_135050 : ordinaryPi (FullData.A.row (135050 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 85109) := ⟨Elkies28.K28R041.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135050 : Fin 149155) 85109
    Elkies28.K28R041.datum106.translatedRoot Elkies28.K28R041.datum107.translatedRoot Elkies28.K28R041.datum108.translatedRoot
    Elkies28.K28R041.datum106.exponent Elkies28.K28R041.datum107.exponent Elkies28.K28R041.datum108.exponent
    Elkies28.K28R041.datum106.root Elkies28.K28R041.datum107.root Elkies28.K28R041.datum108.root
    8323 8324 8325
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum106 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum106 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum106 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8323, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum107 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum107 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum107 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8324, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum108 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum108 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum108 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8325, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135050) =
      [(8323, 2), (8324, 2), (8325, 2)])

/-- Fully split scalar CSR row 135051, above 85133. -/
theorem row_135051 : ordinaryPi (FullData.A.row (135051 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 85133) := ⟨Elkies28.K28R041.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135051 : Fin 149155) 85133
    Elkies28.K28R041.datum109.translatedRoot Elkies28.K28R041.datum110.translatedRoot Elkies28.K28R041.datum111.translatedRoot
    Elkies28.K28R041.datum109.exponent Elkies28.K28R041.datum110.exponent Elkies28.K28R041.datum111.exponent
    Elkies28.K28R041.datum109.root Elkies28.K28R041.datum110.root Elkies28.K28R041.datum111.root
    8326 8327 8328
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum109 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum109 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum109 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum110 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum110 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum110 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum111 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum111 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum111 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8328, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135051) =
      [(8326, 2), (8327, 2), (8328, 2)])

/-- Fully split scalar CSR row 135052, above 85213. -/
theorem row_135052 : ordinaryPi (FullData.A.row (135052 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 85213) := ⟨Elkies28.K28R041.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135052 : Fin 149155) 85213
    Elkies28.K28R041.datum116.translatedRoot Elkies28.K28R041.datum117.translatedRoot Elkies28.K28R041.datum118.translatedRoot
    Elkies28.K28R041.datum116.exponent Elkies28.K28R041.datum117.exponent Elkies28.K28R041.datum118.exponent
    Elkies28.K28R041.datum116.root Elkies28.K28R041.datum117.root Elkies28.K28R041.datum118.root
    8333 8334 8335
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum116 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum116 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum116 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum117 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum117 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum117 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8334, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum118 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum118 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum118 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8335, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135052) =
      [(8333, 2), (8334, 2), (8335, 2)])

/-- Fully split scalar CSR row 135053, above 85303. -/
theorem row_135053 : ordinaryPi (FullData.A.row (135053 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 85303) := ⟨Elkies28.K28R041.datum121.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135053 : Fin 149155) 85303
    Elkies28.K28R041.datum121.translatedRoot Elkies28.K28R041.datum122.translatedRoot Elkies28.K28R041.datum123.translatedRoot
    Elkies28.K28R041.datum121.exponent Elkies28.K28R041.datum122.exponent Elkies28.K28R041.datum123.exponent
    Elkies28.K28R041.datum121.root Elkies28.K28R041.datum122.root Elkies28.K28R041.datum123.root
    8338 8339 8340
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum121 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum121 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum121 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum122 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum122 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum123 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum123 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8340, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135053) =
      [(8338, 2), (8339, 2), (8340, 2)])

/-- Fully split scalar CSR row 135054, above 85429. -/
theorem row_135054 : ordinaryPi (FullData.A.row (135054 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 85429) := ⟨Elkies28.K28R041.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135054 : Fin 149155) 85429
    Elkies28.K28R041.datum131.translatedRoot Elkies28.K28R041.datum132.translatedRoot Elkies28.K28R041.datum133.translatedRoot
    Elkies28.K28R041.datum131.exponent Elkies28.K28R041.datum132.exponent Elkies28.K28R041.datum133.exponent
    Elkies28.K28R041.datum131.root Elkies28.K28R041.datum132.root Elkies28.K28R041.datum133.root
    8348 8349 8350
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum131 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum131 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum132 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum132 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8349, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum133 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum133 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum133 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8350, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135054) =
      [(8348, 2), (8349, 2), (8350, 2)])

/-- Fully split scalar CSR row 135055, above 85439. -/
theorem row_135055 : ordinaryPi (FullData.A.row (135055 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 85439) := ⟨Elkies28.K28R041.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135055 : Fin 149155) 85439
    Elkies28.K28R041.datum134.translatedRoot Elkies28.K28R041.datum135.translatedRoot Elkies28.K28R041.datum136.translatedRoot
    Elkies28.K28R041.datum134.exponent Elkies28.K28R041.datum135.exponent Elkies28.K28R041.datum136.exponent
    Elkies28.K28R041.datum134.root Elkies28.K28R041.datum135.root Elkies28.K28R041.datum136.root
    8351 8352 8353
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum134 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum134 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum135 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum135 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum135 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum136 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum136 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8353, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135055) =
      [(8351, 2), (8352, 2), (8353, 2)])

/-- Fully split scalar CSR row 135056, above 85517. -/
theorem row_135056 : ordinaryPi (FullData.A.row (135056 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 85517) := ⟨Elkies28.K28R041.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135056 : Fin 149155) 85517
    Elkies28.K28R041.datum139.translatedRoot Elkies28.K28R041.datum140.translatedRoot Elkies28.K28R041.datum141.translatedRoot
    Elkies28.K28R041.datum139.exponent Elkies28.K28R041.datum140.exponent Elkies28.K28R041.datum141.exponent
    Elkies28.K28R041.datum139.root Elkies28.K28R041.datum140.root Elkies28.K28R041.datum141.root
    8356 8357 8358
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum139 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum139 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum140 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum140 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum141 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum141 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8358, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135056) =
      [(8356, 2), (8357, 2), (8358, 2)])

/-- Fully split scalar CSR row 135057, above 85523. -/
theorem row_135057 : ordinaryPi (FullData.A.row (135057 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 85523) := ⟨Elkies28.K28R041.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135057 : Fin 149155) 85523
    Elkies28.K28R041.datum142.translatedRoot Elkies28.K28R041.datum143.translatedRoot Elkies28.K28R041.datum144.translatedRoot
    Elkies28.K28R041.datum142.exponent Elkies28.K28R041.datum143.exponent Elkies28.K28R041.datum144.exponent
    Elkies28.K28R041.datum142.root Elkies28.K28R041.datum143.root Elkies28.K28R041.datum144.root
    8359 8360 8361
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum142 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum142 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum142 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum143 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum143 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum144 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum144 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum144 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8361, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135057) =
      [(8359, 2), (8360, 2), (8361, 2)])

/-- Fully split scalar CSR row 135058, above 85531. -/
theorem row_135058 : ordinaryPi (FullData.A.row (135058 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 85531) := ⟨Elkies28.K28R041.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135058 : Fin 149155) 85531
    Elkies28.K28R041.datum145.translatedRoot Elkies28.K28R041.datum146.translatedRoot Elkies28.K28R041.datum147.translatedRoot
    Elkies28.K28R041.datum145.exponent Elkies28.K28R041.datum146.exponent Elkies28.K28R041.datum147.exponent
    Elkies28.K28R041.datum145.root Elkies28.K28R041.datum146.root Elkies28.K28R041.datum147.root
    8362 8363 8364
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum145 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum145 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum146 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum146 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum146 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum147 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum147 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum147 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8364, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135058) =
      [(8362, 2), (8363, 2), (8364, 2)])

/-- Fully split scalar CSR row 135059, above 85577. -/
theorem row_135059 : ordinaryPi (FullData.A.row (135059 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 85577) := ⟨Elkies28.K28R041.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135059 : Fin 149155) 85577
    Elkies28.K28R041.datum148.translatedRoot Elkies28.K28R041.datum149.translatedRoot Elkies28.K28R041.datum150.translatedRoot
    Elkies28.K28R041.datum148.exponent Elkies28.K28R041.datum149.exponent Elkies28.K28R041.datum150.exponent
    Elkies28.K28R041.datum148.root Elkies28.K28R041.datum149.root Elkies28.K28R041.datum150.root
    8365 8366 8367
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum148 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum148 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum148 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum149 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum149 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum149 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8366, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum150 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum150 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum150 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8367, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135059) =
      [(8365, 2), (8366, 2), (8367, 2)])

/-- Fully split scalar CSR row 135060, above 85621. -/
theorem row_135060 : ordinaryPi (FullData.A.row (135060 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 85621) := ⟨Elkies28.K28R041.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135060 : Fin 149155) 85621
    Elkies28.K28R041.datum151.translatedRoot Elkies28.K28R041.datum152.translatedRoot Elkies28.K28R041.datum153.translatedRoot
    Elkies28.K28R041.datum151.exponent Elkies28.K28R041.datum152.exponent Elkies28.K28R041.datum153.exponent
    Elkies28.K28R041.datum151.root Elkies28.K28R041.datum152.root Elkies28.K28R041.datum153.root
    8368 8369 8370
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum151 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum151 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum151 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum152 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum152 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum152 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum153 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum153 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum153 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8370, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135060) =
      [(8368, 2), (8369, 2), (8370, 2)])

/-- Fully split scalar CSR row 135061, above 85703. -/
theorem row_135061 : ordinaryPi (FullData.A.row (135061 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 85703) := ⟨Elkies28.K28R041.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135061 : Fin 149155) 85703
    Elkies28.K28R041.datum156.translatedRoot Elkies28.K28R041.datum157.translatedRoot Elkies28.K28R041.datum158.translatedRoot
    Elkies28.K28R041.datum156.exponent Elkies28.K28R041.datum157.exponent Elkies28.K28R041.datum158.exponent
    Elkies28.K28R041.datum156.root Elkies28.K28R041.datum157.root Elkies28.K28R041.datum158.root
    8373 8374 8375
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum156 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum156 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum157 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum157 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum158 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum158 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8375, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135061) =
      [(8373, 2), (8374, 2), (8375, 2)])

/-- Fully split scalar CSR row 135062, above 85733. -/
theorem row_135062 : ordinaryPi (FullData.A.row (135062 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 85733) := ⟨Elkies28.K28R041.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135062 : Fin 149155) 85733
    Elkies28.K28R041.datum159.translatedRoot Elkies28.K28R041.datum160.translatedRoot Elkies28.K28R041.datum161.translatedRoot
    Elkies28.K28R041.datum159.exponent Elkies28.K28R041.datum160.exponent Elkies28.K28R041.datum161.exponent
    Elkies28.K28R041.datum159.root Elkies28.K28R041.datum160.root Elkies28.K28R041.datum161.root
    8376 8377 8378
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum159 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum159 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum160 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum160 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum161 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum161 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8378, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135062) =
      [(8376, 2), (8377, 2), (8378, 2)])

/-- Fully split scalar CSR row 135063, above 85793. -/
theorem row_135063 : ordinaryPi (FullData.A.row (135063 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 85793) := ⟨Elkies28.K28R041.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135063 : Fin 149155) 85793
    Elkies28.K28R041.datum164.translatedRoot Elkies28.K28R041.datum165.translatedRoot Elkies28.K28R041.datum166.translatedRoot
    Elkies28.K28R041.datum164.exponent Elkies28.K28R041.datum165.exponent Elkies28.K28R041.datum166.exponent
    Elkies28.K28R041.datum164.root Elkies28.K28R041.datum165.root Elkies28.K28R041.datum166.root
    8381 8382 8383
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum164 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum164 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum165 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum165 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum166 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum166 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8383, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135063) =
      [(8381, 2), (8382, 2), (8383, 2)])

/-- Fully split scalar CSR row 135064, above 85817. -/
theorem row_135064 : ordinaryPi (FullData.A.row (135064 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 85817) := ⟨Elkies28.K28R041.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135064 : Fin 149155) 85817
    Elkies28.K28R041.datum167.translatedRoot Elkies28.K28R041.datum168.translatedRoot Elkies28.K28R041.datum169.translatedRoot
    Elkies28.K28R041.datum167.exponent Elkies28.K28R041.datum168.exponent Elkies28.K28R041.datum169.exponent
    Elkies28.K28R041.datum167.root Elkies28.K28R041.datum168.root Elkies28.K28R041.datum169.root
    8384 8385 8386
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum167 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum167 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum168 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum168 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum169 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum169 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8386, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135064) =
      [(8384, 2), (8385, 2), (8386, 2)])

/-- Fully split scalar CSR row 135065, above 85843. -/
theorem row_135065 : ordinaryPi (FullData.A.row (135065 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 85843) := ⟨Elkies28.K28R041.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135065 : Fin 149155) 85843
    Elkies28.K28R041.datum173.translatedRoot Elkies28.K28R041.datum174.translatedRoot Elkies28.K28R041.datum175.translatedRoot
    Elkies28.K28R041.datum173.exponent Elkies28.K28R041.datum174.exponent Elkies28.K28R041.datum175.exponent
    Elkies28.K28R041.datum173.root Elkies28.K28R041.datum174.root Elkies28.K28R041.datum175.root
    8390 8391 8392
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum173 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum173 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum174 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum174 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum175 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum175 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8392, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135065) =
      [(8390, 2), (8391, 2), (8392, 2)])

/-- Fully split scalar CSR row 135066, above 85909. -/
theorem row_135066 : ordinaryPi (FullData.A.row (135066 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 85909) := ⟨Elkies28.K28R041.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135066 : Fin 149155) 85909
    Elkies28.K28R041.datum180.translatedRoot Elkies28.K28R041.datum181.translatedRoot Elkies28.K28R041.datum182.translatedRoot
    Elkies28.K28R041.datum180.exponent Elkies28.K28R041.datum181.exponent Elkies28.K28R041.datum182.exponent
    Elkies28.K28R041.datum180.root Elkies28.K28R041.datum181.root Elkies28.K28R041.datum182.root
    8397 8398 8399
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum180 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum180 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum180 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum181 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum181 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum182 ∈ Elkies28.K28C041.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum182 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8399, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135066) =
      [(8397, 2), (8398, 2), (8399, 2)])

/-- Fully split scalar CSR row 135067, above 85991. -/
theorem row_135067 : ordinaryPi (FullData.A.row (135067 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 85991) := ⟨Elkies28.K28R041.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135067 : Fin 149155) 85991
    Elkies28.K28R041.datum184.translatedRoot Elkies28.K28R041.datum185.translatedRoot Elkies28.K28R041.datum186.translatedRoot
    Elkies28.K28R041.datum184.exponent Elkies28.K28R041.datum185.exponent Elkies28.K28R041.datum186.exponent
    Elkies28.K28R041.datum184.root Elkies28.K28R041.datum185.root Elkies28.K28R041.datum186.root
    8401 8402 8403
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum184 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum184 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum184 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum185 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum185 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum186 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum186 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8403, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135067) =
      [(8401, 2), (8402, 2), (8403, 2)])

/-- Fully split scalar CSR row 135068, above 86011. -/
theorem row_135068 : ordinaryPi (FullData.A.row (135068 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 86011) := ⟨Elkies28.K28R041.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135068 : Fin 149155) 86011
    Elkies28.K28R041.datum187.translatedRoot Elkies28.K28R041.datum188.translatedRoot Elkies28.K28R041.datum189.translatedRoot
    Elkies28.K28R041.datum187.exponent Elkies28.K28R041.datum188.exponent Elkies28.K28R041.datum189.exponent
    Elkies28.K28R041.datum187.root Elkies28.K28R041.datum188.root Elkies28.K28R041.datum189.root
    8404 8405 8406
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum187 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum187 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum188 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum188 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum188 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum189 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum189 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum189 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8406, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135068) =
      [(8404, 2), (8405, 2), (8406, 2)])

/-- Fully split scalar CSR row 135069, above 86131. -/
theorem row_135069 : ordinaryPi (FullData.A.row (135069 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 86131) := ⟨Elkies28.K28R041.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135069 : Fin 149155) 86131
    Elkies28.K28R041.datum196.translatedRoot Elkies28.K28R041.datum197.translatedRoot Elkies28.K28R041.datum198.translatedRoot
    Elkies28.K28R041.datum196.exponent Elkies28.K28R041.datum197.exponent Elkies28.K28R041.datum198.exponent
    Elkies28.K28R041.datum196.root Elkies28.K28R041.datum197.root Elkies28.K28R041.datum198.root
    8413 8414 8415
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum196 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum196 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum196 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8413, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum197 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum197 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum197 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum198 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum198 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum198 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8415, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135069) =
      [(8413, 2), (8414, 2), (8415, 2)])

/-- Fully split scalar CSR row 135070, above 86179. -/
theorem row_135070 : ordinaryPi (FullData.A.row (135070 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 86179) := ⟨Elkies28.K28R042.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135070 : Fin 149155) 86179
    Elkies28.K28R042.datum000.translatedRoot Elkies28.K28R042.datum001.translatedRoot Elkies28.K28R042.datum002.translatedRoot
    Elkies28.K28R042.datum000.exponent Elkies28.K28R042.datum001.exponent Elkies28.K28R042.datum002.exponent
    Elkies28.K28R042.datum000.root Elkies28.K28R042.datum001.root Elkies28.K28R042.datum002.root
    8417 8418 8419
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum000 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum000 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum001 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum001 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum001 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum002 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum002 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum002 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8419, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135070) =
      [(8417, 2), (8418, 2), (8419, 2)])

/-- Fully split scalar CSR row 135071, above 86269. -/
theorem row_135071 : ordinaryPi (FullData.A.row (135071 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 86269) := ⟨Elkies28.K28R042.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135071 : Fin 149155) 86269
    Elkies28.K28R042.datum007.translatedRoot Elkies28.K28R042.datum008.translatedRoot Elkies28.K28R042.datum009.translatedRoot
    Elkies28.K28R042.datum007.exponent Elkies28.K28R042.datum008.exponent Elkies28.K28R042.datum009.exponent
    Elkies28.K28R042.datum007.root Elkies28.K28R042.datum008.root Elkies28.K28R042.datum009.root
    8424 8425 8426
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum007 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum007 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum008 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum008 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum009 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum009 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8426, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135071) =
      [(8424, 2), (8425, 2), (8426, 2)])

/-- Fully split scalar CSR row 135072, above 86291. -/
theorem row_135072 : ordinaryPi (FullData.A.row (135072 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 86291) := ⟨Elkies28.K28R042.datum010.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135072 : Fin 149155) 86291
    Elkies28.K28R042.datum010.translatedRoot Elkies28.K28R042.datum011.translatedRoot Elkies28.K28R042.datum012.translatedRoot
    Elkies28.K28R042.datum010.exponent Elkies28.K28R042.datum011.exponent Elkies28.K28R042.datum012.exponent
    Elkies28.K28R042.datum010.root Elkies28.K28R042.datum011.root Elkies28.K28R042.datum012.root
    8427 8428 8429
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum010 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum010 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum011 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum011 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum012 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum012 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8429, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135072) =
      [(8427, 2), (8428, 2), (8429, 2)])

/-- Fully split scalar CSR row 135073, above 86351. -/
theorem row_135073 : ordinaryPi (FullData.A.row (135073 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 86351) := ⟨Elkies28.K28R042.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135073 : Fin 149155) 86351
    Elkies28.K28R042.datum016.translatedRoot Elkies28.K28R042.datum017.translatedRoot Elkies28.K28R042.datum018.translatedRoot
    Elkies28.K28R042.datum016.exponent Elkies28.K28R042.datum017.exponent Elkies28.K28R042.datum018.exponent
    Elkies28.K28R042.datum016.root Elkies28.K28R042.datum017.root Elkies28.K28R042.datum018.root
    8433 8434 8435
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum016 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum016 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8433, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum017 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum017 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8434, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum018 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum018 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum018 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8435, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135073) =
      [(8433, 2), (8434, 2), (8435, 2)])

/-- Fully split scalar CSR row 135074, above 86369. -/
theorem row_135074 : ordinaryPi (FullData.A.row (135074 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 86369) := ⟨Elkies28.K28R042.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135074 : Fin 149155) 86369
    Elkies28.K28R042.datum021.translatedRoot Elkies28.K28R042.datum022.translatedRoot Elkies28.K28R042.datum023.translatedRoot
    Elkies28.K28R042.datum021.exponent Elkies28.K28R042.datum022.exponent Elkies28.K28R042.datum023.exponent
    Elkies28.K28R042.datum021.root Elkies28.K28R042.datum022.root Elkies28.K28R042.datum023.root
    8438 8439 8440
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum021 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum021 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8438, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum022 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum022 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum023 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum023 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8440, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135074) =
      [(8438, 2), (8439, 2), (8440, 2)])

/-- Fully split scalar CSR row 135075, above 86453. -/
theorem row_135075 : ordinaryPi (FullData.A.row (135075 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 86453) := ⟨Elkies28.K28R042.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135075 : Fin 149155) 86453
    Elkies28.K28R042.datum028.translatedRoot Elkies28.K28R042.datum029.translatedRoot Elkies28.K28R042.datum030.translatedRoot
    Elkies28.K28R042.datum028.exponent Elkies28.K28R042.datum029.exponent Elkies28.K28R042.datum030.exponent
    Elkies28.K28R042.datum028.root Elkies28.K28R042.datum029.root Elkies28.K28R042.datum030.root
    8445 8446 8447
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum028 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum028 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum028 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum029 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum029 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum029 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum030 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum030 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum030 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8447, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135075) =
      [(8445, 2), (8446, 2), (8447, 2)])

/-- Fully split scalar CSR row 135076, above 86467. -/
theorem row_135076 : ordinaryPi (FullData.A.row (135076 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 86467) := ⟨Elkies28.K28R042.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135076 : Fin 149155) 86467
    Elkies28.K28R042.datum031.translatedRoot Elkies28.K28R042.datum032.translatedRoot Elkies28.K28R042.datum033.translatedRoot
    Elkies28.K28R042.datum031.exponent Elkies28.K28R042.datum032.exponent Elkies28.K28R042.datum033.exponent
    Elkies28.K28R042.datum031.root Elkies28.K28R042.datum032.root Elkies28.K28R042.datum033.root
    8448 8449 8450
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum031 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum031 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum031 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum032 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum032 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum032 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum033 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum033 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8450, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135076) =
      [(8448, 2), (8449, 2), (8450, 2)])

/-- Fully split scalar CSR row 135077, above 86711. -/
theorem row_135077 : ordinaryPi (FullData.A.row (135077 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 86711) := ⟨Elkies28.K28R042.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135077 : Fin 149155) 86711
    Elkies28.K28R042.datum045.translatedRoot Elkies28.K28R042.datum046.translatedRoot Elkies28.K28R042.datum047.translatedRoot
    Elkies28.K28R042.datum045.exponent Elkies28.K28R042.datum046.exponent Elkies28.K28R042.datum047.exponent
    Elkies28.K28R042.datum045.root Elkies28.K28R042.datum046.root Elkies28.K28R042.datum047.root
    8462 8463 8464
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum045 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum045 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum046 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum046 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum047 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum047 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8464, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135077) =
      [(8462, 2), (8463, 2), (8464, 2)])

/-- Fully split scalar CSR row 135078, above 86771. -/
theorem row_135078 : ordinaryPi (FullData.A.row (135078 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 86771) := ⟨Elkies28.K28R042.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135078 : Fin 149155) 86771
    Elkies28.K28R042.datum051.translatedRoot Elkies28.K28R042.datum052.translatedRoot Elkies28.K28R042.datum053.translatedRoot
    Elkies28.K28R042.datum051.exponent Elkies28.K28R042.datum052.exponent Elkies28.K28R042.datum053.exponent
    Elkies28.K28R042.datum051.root Elkies28.K28R042.datum052.root Elkies28.K28R042.datum053.root
    8468 8469 8470
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum051 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum051 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum051 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum052 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum052 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum052 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum053 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum053 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum053 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8470, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135078) =
      [(8468, 2), (8469, 2), (8470, 2)])

/-- Fully split scalar CSR row 135079, above 86869. -/
theorem row_135079 : ordinaryPi (FullData.A.row (135079 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 86869) := ⟨Elkies28.K28R042.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135079 : Fin 149155) 86869
    Elkies28.K28R042.datum058.translatedRoot Elkies28.K28R042.datum059.translatedRoot Elkies28.K28R042.datum060.translatedRoot
    Elkies28.K28R042.datum058.exponent Elkies28.K28R042.datum059.exponent Elkies28.K28R042.datum060.exponent
    Elkies28.K28R042.datum058.root Elkies28.K28R042.datum059.root Elkies28.K28R042.datum060.root
    8475 8476 8477
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum058 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum058 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum059 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum059 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum060 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum060 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8477, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135079) =
      [(8475, 2), (8476, 2), (8477, 2)])

/-- Fully split scalar CSR row 135080, above 86951. -/
theorem row_135080 : ordinaryPi (FullData.A.row (135080 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 86951) := ⟨Elkies28.K28R042.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135080 : Fin 149155) 86951
    Elkies28.K28R042.datum065.translatedRoot Elkies28.K28R042.datum066.translatedRoot Elkies28.K28R042.datum067.translatedRoot
    Elkies28.K28R042.datum065.exponent Elkies28.K28R042.datum066.exponent Elkies28.K28R042.datum067.exponent
    Elkies28.K28R042.datum065.root Elkies28.K28R042.datum066.root Elkies28.K28R042.datum067.root
    8482 8483 8484
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum065 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum065 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum065 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum066 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum066 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum067 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum067 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum067 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8484, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135080) =
      [(8482, 2), (8483, 2), (8484, 2)])

/-- Fully split scalar CSR row 135081, above 86959. -/
theorem row_135081 : ordinaryPi (FullData.A.row (135081 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 86959) := ⟨Elkies28.K28R042.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135081 : Fin 149155) 86959
    Elkies28.K28R042.datum068.translatedRoot Elkies28.K28R042.datum069.translatedRoot Elkies28.K28R042.datum070.translatedRoot
    Elkies28.K28R042.datum068.exponent Elkies28.K28R042.datum069.exponent Elkies28.K28R042.datum070.exponent
    Elkies28.K28R042.datum068.root Elkies28.K28R042.datum069.root Elkies28.K28R042.datum070.root
    8485 8486 8487
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum068 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum068 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum068 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum069 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum069 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum069 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum070 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum070 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8487, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135081) =
      [(8485, 2), (8486, 2), (8487, 2)])

/-- Fully split scalar CSR row 135082, above 87151. -/
theorem row_135082 : ordinaryPi (FullData.A.row (135082 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 87151) := ⟨Elkies28.K28R042.datum086.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135082 : Fin 149155) 87151
    Elkies28.K28R042.datum086.translatedRoot Elkies28.K28R042.datum087.translatedRoot Elkies28.K28R042.datum088.translatedRoot
    Elkies28.K28R042.datum086.exponent Elkies28.K28R042.datum087.exponent Elkies28.K28R042.datum088.exponent
    Elkies28.K28R042.datum086.root Elkies28.K28R042.datum087.root Elkies28.K28R042.datum088.root
    8503 8504 8505
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum086 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum086 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum087 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum087 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum088 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum088 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum088 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8505, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135082) =
      [(8503, 2), (8504, 2), (8505, 2)])

/-- Fully split scalar CSR row 135083, above 87181. -/
theorem row_135083 : ordinaryPi (FullData.A.row (135083 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 87181) := ⟨Elkies28.K28R042.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135083 : Fin 149155) 87181
    Elkies28.K28R042.datum090.translatedRoot Elkies28.K28R042.datum091.translatedRoot Elkies28.K28R042.datum092.translatedRoot
    Elkies28.K28R042.datum090.exponent Elkies28.K28R042.datum091.exponent Elkies28.K28R042.datum092.exponent
    Elkies28.K28R042.datum090.root Elkies28.K28R042.datum091.root Elkies28.K28R042.datum092.root
    8507 8508 8509
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum090 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum090 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum090 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum091 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum091 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum092 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum092 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8509, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135083) =
      [(8507, 2), (8508, 2), (8509, 2)])

/-- Fully split scalar CSR row 135084, above 87211. -/
theorem row_135084 : ordinaryPi (FullData.A.row (135084 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 87211) := ⟨Elkies28.K28R042.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135084 : Fin 149155) 87211
    Elkies28.K28R042.datum094.translatedRoot Elkies28.K28R042.datum095.translatedRoot Elkies28.K28R042.datum096.translatedRoot
    Elkies28.K28R042.datum094.exponent Elkies28.K28R042.datum095.exponent Elkies28.K28R042.datum096.exponent
    Elkies28.K28R042.datum094.root Elkies28.K28R042.datum095.root Elkies28.K28R042.datum096.root
    8511 8512 8513
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum094 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum094 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum095 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum095 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum096 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum096 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8513, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135084) =
      [(8511, 2), (8512, 2), (8513, 2)])

/-- Fully split scalar CSR row 135085, above 87221. -/
theorem row_135085 : ordinaryPi (FullData.A.row (135085 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 87221) := ⟨Elkies28.K28R042.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135085 : Fin 149155) 87221
    Elkies28.K28R042.datum097.translatedRoot Elkies28.K28R042.datum098.translatedRoot Elkies28.K28R042.datum099.translatedRoot
    Elkies28.K28R042.datum097.exponent Elkies28.K28R042.datum098.exponent Elkies28.K28R042.datum099.exponent
    Elkies28.K28R042.datum097.root Elkies28.K28R042.datum098.root Elkies28.K28R042.datum099.root
    8514 8515 8516
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum097 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum097 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum097 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum098 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum098 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum099 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum099 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum099 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8516, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135085) =
      [(8514, 2), (8515, 2), (8516, 2)])

/-- Fully split scalar CSR row 135086, above 87541. -/
theorem row_135086 : ordinaryPi (FullData.A.row (135086 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 87541) := ⟨Elkies28.K28R042.datum121.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135086 : Fin 149155) 87541
    Elkies28.K28R042.datum121.translatedRoot Elkies28.K28R042.datum122.translatedRoot Elkies28.K28R042.datum123.translatedRoot
    Elkies28.K28R042.datum121.exponent Elkies28.K28R042.datum122.exponent Elkies28.K28R042.datum123.exponent
    Elkies28.K28R042.datum121.root Elkies28.K28R042.datum122.root Elkies28.K28R042.datum123.root
    8538 8539 8540
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum121 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum121 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum121 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum122 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum122 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum123 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum123 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8540, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135086) =
      [(8538, 2), (8539, 2), (8540, 2)])

/-- Fully split scalar CSR row 135087, above 87547. -/
theorem row_135087 : ordinaryPi (FullData.A.row (135087 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 87547) := ⟨Elkies28.K28R042.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135087 : Fin 149155) 87547
    Elkies28.K28R042.datum124.translatedRoot Elkies28.K28R042.datum125.translatedRoot Elkies28.K28R042.datum126.translatedRoot
    Elkies28.K28R042.datum124.exponent Elkies28.K28R042.datum125.exponent Elkies28.K28R042.datum126.exponent
    Elkies28.K28R042.datum124.root Elkies28.K28R042.datum125.root Elkies28.K28R042.datum126.root
    8541 8542 8543
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum124 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum124 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum125 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum125 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum125 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum126 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum126 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum126 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8543, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135087) =
      [(8541, 2), (8542, 2), (8543, 2)])

/-- Fully split scalar CSR row 135088, above 87671. -/
theorem row_135088 : ordinaryPi (FullData.A.row (135088 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 87671) := ⟨Elkies28.K28R042.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135088 : Fin 149155) 87671
    Elkies28.K28R042.datum134.translatedRoot Elkies28.K28R042.datum135.translatedRoot Elkies28.K28R042.datum136.translatedRoot
    Elkies28.K28R042.datum134.exponent Elkies28.K28R042.datum135.exponent Elkies28.K28R042.datum136.exponent
    Elkies28.K28R042.datum134.root Elkies28.K28R042.datum135.root Elkies28.K28R042.datum136.root
    8551 8552 8553
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum134 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum134 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum134 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum135 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum135 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum135 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum136 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum136 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8553, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135088) =
      [(8551, 2), (8552, 2), (8553, 2)])

/-- Fully split scalar CSR row 135089, above 87691. -/
theorem row_135089 : ordinaryPi (FullData.A.row (135089 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 87691) := ⟨Elkies28.K28R042.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135089 : Fin 149155) 87691
    Elkies28.K28R042.datum139.translatedRoot Elkies28.K28R042.datum140.translatedRoot Elkies28.K28R042.datum141.translatedRoot
    Elkies28.K28R042.datum139.exponent Elkies28.K28R042.datum140.exponent Elkies28.K28R042.datum141.exponent
    Elkies28.K28R042.datum139.root Elkies28.K28R042.datum140.root Elkies28.K28R042.datum141.root
    8556 8557 8558
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum139 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum139 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum140 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum140 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum141 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum141 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8558, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135089) =
      [(8556, 2), (8557, 2), (8558, 2)])

/-- Fully split scalar CSR row 135090, above 87721. -/
theorem row_135090 : ordinaryPi (FullData.A.row (135090 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 87721) := ⟨Elkies28.K28R042.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135090 : Fin 149155) 87721
    Elkies28.K28R042.datum143.translatedRoot Elkies28.K28R042.datum144.translatedRoot Elkies28.K28R042.datum145.translatedRoot
    Elkies28.K28R042.datum143.exponent Elkies28.K28R042.datum144.exponent Elkies28.K28R042.datum145.exponent
    Elkies28.K28R042.datum143.root Elkies28.K28R042.datum144.root Elkies28.K28R042.datum145.root
    8560 8561 8562
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum143 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum143 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum143 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum144 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum144 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum144 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum145 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum145 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum145 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8562, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135090) =
      [(8560, 2), (8561, 2), (8562, 2)])

/-- Fully split scalar CSR row 135091, above 87797. -/
theorem row_135091 : ordinaryPi (FullData.A.row (135091 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 87797) := ⟨Elkies28.K28R042.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135091 : Fin 149155) 87797
    Elkies28.K28R042.datum149.translatedRoot Elkies28.K28R042.datum150.translatedRoot Elkies28.K28R042.datum151.translatedRoot
    Elkies28.K28R042.datum149.exponent Elkies28.K28R042.datum150.exponent Elkies28.K28R042.datum151.exponent
    Elkies28.K28R042.datum149.root Elkies28.K28R042.datum150.root Elkies28.K28R042.datum151.root
    8566 8567 8568
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum149 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum149 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum149 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum150 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum150 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum150 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum151 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum151 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum151 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8568, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135091) =
      [(8566, 2), (8567, 2), (8568, 2)])

/-- Fully split scalar CSR row 135092, above 87887. -/
theorem row_135092 : ordinaryPi (FullData.A.row (135092 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 87887) := ⟨Elkies28.K28R042.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135092 : Fin 149155) 87887
    Elkies28.K28R042.datum156.translatedRoot Elkies28.K28R042.datum157.translatedRoot Elkies28.K28R042.datum158.translatedRoot
    Elkies28.K28R042.datum156.exponent Elkies28.K28R042.datum157.exponent Elkies28.K28R042.datum158.exponent
    Elkies28.K28R042.datum156.root Elkies28.K28R042.datum157.root Elkies28.K28R042.datum158.root
    8573 8574 8575
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum156 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum156 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum156 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum157 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum157 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum157 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum158 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum158 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum158 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8575, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135092) =
      [(8573, 2), (8574, 2), (8575, 2)])

/-- Fully split scalar CSR row 135093, above 87977. -/
theorem row_135093 : ordinaryPi (FullData.A.row (135093 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 87977) := ⟨Elkies28.K28R042.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135093 : Fin 149155) 87977
    Elkies28.K28R042.datum162.translatedRoot Elkies28.K28R042.datum163.translatedRoot Elkies28.K28R042.datum164.translatedRoot
    Elkies28.K28R042.datum162.exponent Elkies28.K28R042.datum163.exponent Elkies28.K28R042.datum164.exponent
    Elkies28.K28R042.datum162.root Elkies28.K28R042.datum163.root Elkies28.K28R042.datum164.root
    8579 8580 8581
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum162 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum162 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum162 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum163 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum163 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum163 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum164 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum164 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8581, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135093) =
      [(8579, 2), (8580, 2), (8581, 2)])

/-- Fully split scalar CSR row 135094, above 87991. -/
theorem row_135094 : ordinaryPi (FullData.A.row (135094 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 87991) := ⟨Elkies28.K28R042.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135094 : Fin 149155) 87991
    Elkies28.K28R042.datum165.translatedRoot Elkies28.K28R042.datum166.translatedRoot Elkies28.K28R042.datum167.translatedRoot
    Elkies28.K28R042.datum165.exponent Elkies28.K28R042.datum166.exponent Elkies28.K28R042.datum167.exponent
    Elkies28.K28R042.datum165.root Elkies28.K28R042.datum166.root Elkies28.K28R042.datum167.root
    8582 8583 8584
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum165 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum165 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum166 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum166 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum167 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum167 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum167 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8584, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135094) =
      [(8582, 2), (8583, 2), (8584, 2)])

/-- Fully split scalar CSR row 135095, above 88001. -/
theorem row_135095 : ordinaryPi (FullData.A.row (135095 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 88001) := ⟨Elkies28.K28R042.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135095 : Fin 149155) 88001
    Elkies28.K28R042.datum168.translatedRoot Elkies28.K28R042.datum169.translatedRoot Elkies28.K28R042.datum170.translatedRoot
    Elkies28.K28R042.datum168.exponent Elkies28.K28R042.datum169.exponent Elkies28.K28R042.datum170.exponent
    Elkies28.K28R042.datum168.root Elkies28.K28R042.datum169.root Elkies28.K28R042.datum170.root
    8585 8586 8587
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum168 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum168 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum168 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum169 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum169 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum169 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum170 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum170 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum170 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8587, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135095) =
      [(8585, 2), (8586, 2), (8587, 2)])

/-- Fully split scalar CSR row 135096, above 88037. -/
theorem row_135096 : ordinaryPi (FullData.A.row (135096 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 88037) := ⟨Elkies28.K28R042.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135096 : Fin 149155) 88037
    Elkies28.K28R042.datum171.translatedRoot Elkies28.K28R042.datum172.translatedRoot Elkies28.K28R042.datum173.translatedRoot
    Elkies28.K28R042.datum171.exponent Elkies28.K28R042.datum172.exponent Elkies28.K28R042.datum173.exponent
    Elkies28.K28R042.datum171.root Elkies28.K28R042.datum172.root Elkies28.K28R042.datum173.root
    8588 8589 8590
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum171 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum171 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum171 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8588, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum172 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum172 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum172 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum173 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum173 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8590, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135096) =
      [(8588, 2), (8589, 2), (8590, 2)])

/-- Fully split scalar CSR row 135097, above 88069. -/
theorem row_135097 : ordinaryPi (FullData.A.row (135097 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 88069) := ⟨Elkies28.K28R042.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135097 : Fin 149155) 88069
    Elkies28.K28R042.datum174.translatedRoot Elkies28.K28R042.datum175.translatedRoot Elkies28.K28R042.datum176.translatedRoot
    Elkies28.K28R042.datum174.exponent Elkies28.K28R042.datum175.exponent Elkies28.K28R042.datum176.exponent
    Elkies28.K28R042.datum174.root Elkies28.K28R042.datum175.root Elkies28.K28R042.datum176.root
    8591 8592 8593
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum174 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum174 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum175 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum175 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum176 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum176 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8593, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135097) =
      [(8591, 2), (8592, 2), (8593, 2)])

/-- Fully split scalar CSR row 135098, above 88223. -/
theorem row_135098 : ordinaryPi (FullData.A.row (135098 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 88223) := ⟨Elkies28.K28R042.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135098 : Fin 149155) 88223
    Elkies28.K28R042.datum181.translatedRoot Elkies28.K28R042.datum182.translatedRoot Elkies28.K28R042.datum183.translatedRoot
    Elkies28.K28R042.datum181.exponent Elkies28.K28R042.datum182.exponent Elkies28.K28R042.datum183.exponent
    Elkies28.K28R042.datum181.root Elkies28.K28R042.datum182.root Elkies28.K28R042.datum183.root
    8598 8599 8600
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum181 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum181 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum181 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum182 ∈ Elkies28.K28C042.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum182 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum182 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum183 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum183 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum183 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8600, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135098) =
      [(8598, 2), (8599, 2), (8600, 2)])

/-- Fully split scalar CSR row 135099, above 88339. -/
theorem row_135099 : ordinaryPi (FullData.A.row (135099 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 88339) := ⟨Elkies28.K28R042.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135099 : Fin 149155) 88339
    Elkies28.K28R042.datum190.translatedRoot Elkies28.K28R042.datum191.translatedRoot Elkies28.K28R042.datum192.translatedRoot
    Elkies28.K28R042.datum190.exponent Elkies28.K28R042.datum191.exponent Elkies28.K28R042.datum192.exponent
    Elkies28.K28R042.datum190.root Elkies28.K28R042.datum191.root Elkies28.K28R042.datum192.root
    8607 8608 8609
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum190 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum190 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum190 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8607, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum191 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum191 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum191 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum192 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum192 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum192 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8609, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135099) =
      [(8607, 2), (8608, 2), (8609, 2)])

/-- Fully split scalar CSR row 135100, above 88427. -/
theorem row_135100 : ordinaryPi (FullData.A.row (135100 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 88427) := ⟨Elkies28.K28R042.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135100 : Fin 149155) 88427
    Elkies28.K28R042.datum195.translatedRoot Elkies28.K28R042.datum196.translatedRoot Elkies28.K28R042.datum197.translatedRoot
    Elkies28.K28R042.datum195.exponent Elkies28.K28R042.datum196.exponent Elkies28.K28R042.datum197.exponent
    Elkies28.K28R042.datum195.root Elkies28.K28R042.datum196.root Elkies28.K28R042.datum197.root
    8612 8613 8614
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum195 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum195 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum195 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum196 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum196 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum196 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum197 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum197 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum197 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8614, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135100) =
      [(8612, 2), (8613, 2), (8614, 2)])

/-- Fully split scalar CSR row 135101, above 88469. -/
theorem row_135101 : ordinaryPi (FullData.A.row (135101 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 88469) := ⟨Elkies28.K28R042.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135101 : Fin 149155) 88469
    Elkies28.K28R042.datum198.translatedRoot Elkies28.K28R042.datum199.translatedRoot Elkies28.K28R043.datum000.translatedRoot
    Elkies28.K28R042.datum198.exponent Elkies28.K28R042.datum199.exponent Elkies28.K28R043.datum000.exponent
    Elkies28.K28R042.datum198.root Elkies28.K28R042.datum199.root Elkies28.K28R043.datum000.root
    8615 8616 8617
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum198 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum198 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum198 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum199 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum199 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum199 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R042.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R042.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum000 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum000 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum000 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8617, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135101) =
      [(8615, 2), (8616, 2), (8617, 2)])

/-- Fully split scalar CSR row 135102, above 88499. -/
theorem row_135102 : ordinaryPi (FullData.A.row (135102 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 88499) := ⟨Elkies28.K28R043.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135102 : Fin 149155) 88499
    Elkies28.K28R043.datum003.translatedRoot Elkies28.K28R043.datum004.translatedRoot Elkies28.K28R043.datum005.translatedRoot
    Elkies28.K28R043.datum003.exponent Elkies28.K28R043.datum004.exponent Elkies28.K28R043.datum005.exponent
    Elkies28.K28R043.datum003.root Elkies28.K28R043.datum004.root Elkies28.K28R043.datum005.root
    8620 8621 8622
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum003 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum003 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum003 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum004 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum004 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum004 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum005 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum005 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum005 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8622, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135102) =
      [(8620, 2), (8621, 2), (8622, 2)])

/-- Fully split scalar CSR row 135103, above 88609. -/
theorem row_135103 : ordinaryPi (FullData.A.row (135103 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 88609) := ⟨Elkies28.K28R043.datum010.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135103 : Fin 149155) 88609
    Elkies28.K28R043.datum010.translatedRoot Elkies28.K28R043.datum011.translatedRoot Elkies28.K28R043.datum012.translatedRoot
    Elkies28.K28R043.datum010.exponent Elkies28.K28R043.datum011.exponent Elkies28.K28R043.datum012.exponent
    Elkies28.K28R043.datum010.root Elkies28.K28R043.datum011.root Elkies28.K28R043.datum012.root
    8627 8628 8629
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum010 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum010 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum010 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum011 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum011 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum011 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum012 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum012 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum012 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8629, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135103) =
      [(8627, 2), (8628, 2), (8629, 2)])

/-- Fully split scalar CSR row 135104, above 88643. -/
theorem row_135104 : ordinaryPi (FullData.A.row (135104 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 88643) := ⟨Elkies28.K28R043.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135104 : Fin 149155) 88643
    Elkies28.K28R043.datum013.translatedRoot Elkies28.K28R043.datum014.translatedRoot Elkies28.K28R043.datum015.translatedRoot
    Elkies28.K28R043.datum013.exponent Elkies28.K28R043.datum014.exponent Elkies28.K28R043.datum015.exponent
    Elkies28.K28R043.datum013.root Elkies28.K28R043.datum014.root Elkies28.K28R043.datum015.root
    8630 8631 8632
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum013 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum013 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum013 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum014 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum014 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum014 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum015 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum015 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum015 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8632, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135104) =
      [(8630, 2), (8631, 2), (8632, 2)])

/-- Fully split scalar CSR row 135105, above 88651. -/
theorem row_135105 : ordinaryPi (FullData.A.row (135105 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 88651) := ⟨Elkies28.K28R043.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135105 : Fin 149155) 88651
    Elkies28.K28R043.datum016.translatedRoot Elkies28.K28R043.datum017.translatedRoot Elkies28.K28R043.datum018.translatedRoot
    Elkies28.K28R043.datum016.exponent Elkies28.K28R043.datum017.exponent Elkies28.K28R043.datum018.exponent
    Elkies28.K28R043.datum016.root Elkies28.K28R043.datum017.root Elkies28.K28R043.datum018.root
    8633 8634 8635
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum016 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum016 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum017 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum017 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum017 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum018 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum018 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum018 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8635, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135105) =
      [(8633, 2), (8634, 2), (8635, 2)])

/-- Fully split scalar CSR row 135106, above 88793. -/
theorem row_135106 : ordinaryPi (FullData.A.row (135106 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 88793) := ⟨Elkies28.K28R043.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135106 : Fin 149155) 88793
    Elkies28.K28R043.datum026.translatedRoot Elkies28.K28R043.datum027.translatedRoot Elkies28.K28R043.datum028.translatedRoot
    Elkies28.K28R043.datum026.exponent Elkies28.K28R043.datum027.exponent Elkies28.K28R043.datum028.exponent
    Elkies28.K28R043.datum026.root Elkies28.K28R043.datum027.root Elkies28.K28R043.datum028.root
    8643 8644 8645
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum026 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum026 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum027 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum027 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum028 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum028 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum028 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8645, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135106) =
      [(8643, 2), (8644, 2), (8645, 2)])

/-- Fully split scalar CSR row 135107, above 88853. -/
theorem row_135107 : ordinaryPi (FullData.A.row (135107 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 88853) := ⟨Elkies28.K28R043.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135107 : Fin 149155) 88853
    Elkies28.K28R043.datum035.translatedRoot Elkies28.K28R043.datum036.translatedRoot Elkies28.K28R043.datum037.translatedRoot
    Elkies28.K28R043.datum035.exponent Elkies28.K28R043.datum036.exponent Elkies28.K28R043.datum037.exponent
    Elkies28.K28R043.datum035.root Elkies28.K28R043.datum036.root Elkies28.K28R043.datum037.root
    8652 8653 8654
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum035 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum035 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8652, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum036 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum036 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum036 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum037 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum037 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum037 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8654, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135107) =
      [(8652, 2), (8653, 2), (8654, 2)])

/-- Fully split scalar CSR row 135108, above 89003. -/
theorem row_135108 : ordinaryPi (FullData.A.row (135108 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 89003) := ⟨Elkies28.K28R043.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135108 : Fin 149155) 89003
    Elkies28.K28R043.datum043.translatedRoot Elkies28.K28R043.datum044.translatedRoot Elkies28.K28R043.datum045.translatedRoot
    Elkies28.K28R043.datum043.exponent Elkies28.K28R043.datum044.exponent Elkies28.K28R043.datum045.exponent
    Elkies28.K28R043.datum043.root Elkies28.K28R043.datum044.root Elkies28.K28R043.datum045.root
    8660 8661 8662
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum043 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum043 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum043 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum044 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum044 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum044 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum045 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum045 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8662, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135108) =
      [(8660, 2), (8661, 2), (8662, 2)])

/-- Fully split scalar CSR row 135109, above 89137. -/
theorem row_135109 : ordinaryPi (FullData.A.row (135109 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 89137) := ⟨Elkies28.K28R043.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135109 : Fin 149155) 89137
    Elkies28.K28R043.datum058.translatedRoot Elkies28.K28R043.datum059.translatedRoot Elkies28.K28R043.datum060.translatedRoot
    Elkies28.K28R043.datum058.exponent Elkies28.K28R043.datum059.exponent Elkies28.K28R043.datum060.exponent
    Elkies28.K28R043.datum058.root Elkies28.K28R043.datum059.root Elkies28.K28R043.datum060.root
    8675 8676 8677
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum058 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum058 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8675, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum059 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum059 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum059 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum060 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum060 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum060 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8677, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135109) =
      [(8675, 2), (8676, 2), (8677, 2)])

/-- Fully split scalar CSR row 135110, above 89213. -/
theorem row_135110 : ordinaryPi (FullData.A.row (135110 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 89213) := ⟨Elkies28.K28R043.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135110 : Fin 149155) 89213
    Elkies28.K28R043.datum064.translatedRoot Elkies28.K28R043.datum065.translatedRoot Elkies28.K28R043.datum066.translatedRoot
    Elkies28.K28R043.datum064.exponent Elkies28.K28R043.datum065.exponent Elkies28.K28R043.datum066.exponent
    Elkies28.K28R043.datum064.root Elkies28.K28R043.datum065.root Elkies28.K28R043.datum066.root
    8681 8682 8683
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum064 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum064 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum064 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum065 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum065 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum065 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8682, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum066 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum066 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum066 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8683, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135110) =
      [(8681, 2), (8682, 2), (8683, 2)])

/-- Fully split scalar CSR row 135111, above 89371. -/
theorem row_135111 : ordinaryPi (FullData.A.row (135111 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 89371) := ⟨Elkies28.K28R043.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135111 : Fin 149155) 89371
    Elkies28.K28R043.datum074.translatedRoot Elkies28.K28R043.datum075.translatedRoot Elkies28.K28R043.datum076.translatedRoot
    Elkies28.K28R043.datum074.exponent Elkies28.K28R043.datum075.exponent Elkies28.K28R043.datum076.exponent
    Elkies28.K28R043.datum074.root Elkies28.K28R043.datum075.root Elkies28.K28R043.datum076.root
    8691 8692 8693
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum074 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum074 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum074 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum075 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum075 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum075 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum076 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum076 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum076 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8693, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135111) =
      [(8691, 2), (8692, 2), (8693, 2)])

/-- Fully split scalar CSR row 135112, above 89449. -/
theorem row_135112 : ordinaryPi (FullData.A.row (135112 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 89449) := ⟨Elkies28.K28R043.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135112 : Fin 149155) 89449
    Elkies28.K28R043.datum082.translatedRoot Elkies28.K28R043.datum083.translatedRoot Elkies28.K28R043.datum084.translatedRoot
    Elkies28.K28R043.datum082.exponent Elkies28.K28R043.datum083.exponent Elkies28.K28R043.datum084.exponent
    Elkies28.K28R043.datum082.root Elkies28.K28R043.datum083.root Elkies28.K28R043.datum084.root
    8699 8700 8701
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum082 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum082 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum083 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum083 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum083 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum084 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum084 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8701, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135112) =
      [(8699, 2), (8700, 2), (8701, 2)])

/-- Fully split scalar CSR row 135113, above 89501. -/
theorem row_135113 : ordinaryPi (FullData.A.row (135113 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 89501) := ⟨Elkies28.K28R043.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135113 : Fin 149155) 89501
    Elkies28.K28R043.datum087.translatedRoot Elkies28.K28R043.datum088.translatedRoot Elkies28.K28R043.datum089.translatedRoot
    Elkies28.K28R043.datum087.exponent Elkies28.K28R043.datum088.exponent Elkies28.K28R043.datum089.exponent
    Elkies28.K28R043.datum087.root Elkies28.K28R043.datum088.root Elkies28.K28R043.datum089.root
    8704 8705 8706
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum087 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum087 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum087 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum088 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum088 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum088 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum089 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum089 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum089 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8706, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135113) =
      [(8704, 2), (8705, 2), (8706, 2)])

/-- Fully split scalar CSR row 135114, above 89521. -/
theorem row_135114 : ordinaryPi (FullData.A.row (135114 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 89521) := ⟨Elkies28.K28R043.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135114 : Fin 149155) 89521
    Elkies28.K28R043.datum091.translatedRoot Elkies28.K28R043.datum092.translatedRoot Elkies28.K28R043.datum093.translatedRoot
    Elkies28.K28R043.datum091.exponent Elkies28.K28R043.datum092.exponent Elkies28.K28R043.datum093.exponent
    Elkies28.K28R043.datum091.root Elkies28.K28R043.datum092.root Elkies28.K28R043.datum093.root
    8708 8709 8710
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum091 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum091 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum091 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum092 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum092 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum092 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum093 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum093 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum093 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8710, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135114) =
      [(8708, 2), (8709, 2), (8710, 2)])

/-- Fully split scalar CSR row 135115, above 89599. -/
theorem row_135115 : ordinaryPi (FullData.A.row (135115 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 89599) := ⟨Elkies28.K28R043.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135115 : Fin 149155) 89599
    Elkies28.K28R043.datum098.translatedRoot Elkies28.K28R043.datum099.translatedRoot Elkies28.K28R043.datum100.translatedRoot
    Elkies28.K28R043.datum098.exponent Elkies28.K28R043.datum099.exponent Elkies28.K28R043.datum100.exponent
    Elkies28.K28R043.datum098.root Elkies28.K28R043.datum099.root Elkies28.K28R043.datum100.root
    8715 8716 8717
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum098 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum098 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum099 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum099 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum099 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum100 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum100 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8717, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135115) =
      [(8715, 2), (8716, 2), (8717, 2)])

/-- Fully split scalar CSR row 135116, above 89891. -/
theorem row_135116 : ordinaryPi (FullData.A.row (135116 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 89891) := ⟨Elkies28.K28R043.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135116 : Fin 149155) 89891
    Elkies28.K28R043.datum116.translatedRoot Elkies28.K28R043.datum117.translatedRoot Elkies28.K28R043.datum118.translatedRoot
    Elkies28.K28R043.datum116.exponent Elkies28.K28R043.datum117.exponent Elkies28.K28R043.datum118.exponent
    Elkies28.K28R043.datum116.root Elkies28.K28R043.datum117.root Elkies28.K28R043.datum118.root
    8733 8734 8735
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum116 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum116 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum116 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum117 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum117 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum117 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum118 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum118 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum118 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8735, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135116) =
      [(8733, 2), (8734, 2), (8735, 2)])

/-- Fully split scalar CSR row 135117, above 89897. -/
theorem row_135117 : ordinaryPi (FullData.A.row (135117 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 89897) := ⟨Elkies28.K28R043.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135117 : Fin 149155) 89897
    Elkies28.K28R043.datum119.translatedRoot Elkies28.K28R043.datum120.translatedRoot Elkies28.K28R043.datum121.translatedRoot
    Elkies28.K28R043.datum119.exponent Elkies28.K28R043.datum120.exponent Elkies28.K28R043.datum121.exponent
    Elkies28.K28R043.datum119.root Elkies28.K28R043.datum120.root Elkies28.K28R043.datum121.root
    8736 8737 8738
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum119 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum119 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum120 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum120 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum121 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum121 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum121 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8738, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135117) =
      [(8736, 2), (8737, 2), (8738, 2)])

/-- Fully split scalar CSR row 135118, above 89963. -/
theorem row_135118 : ordinaryPi (FullData.A.row (135118 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 89963) := ⟨Elkies28.K28R043.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135118 : Fin 149155) 89963
    Elkies28.K28R043.datum127.translatedRoot Elkies28.K28R043.datum128.translatedRoot Elkies28.K28R043.datum129.translatedRoot
    Elkies28.K28R043.datum127.exponent Elkies28.K28R043.datum128.exponent Elkies28.K28R043.datum129.exponent
    Elkies28.K28R043.datum127.root Elkies28.K28R043.datum128.root Elkies28.K28R043.datum129.root
    8744 8745 8746
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum127 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum127 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum127 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum128 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum128 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum128 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum129 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum129 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum129 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8746, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135118) =
      [(8744, 2), (8745, 2), (8746, 2)])

/-- Fully split scalar CSR row 135119, above 89989. -/
theorem row_135119 : ordinaryPi (FullData.A.row (135119 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 89989) := ⟨Elkies28.K28R043.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135119 : Fin 149155) 89989
    Elkies28.K28R043.datum130.translatedRoot Elkies28.K28R043.datum131.translatedRoot Elkies28.K28R043.datum132.translatedRoot
    Elkies28.K28R043.datum130.exponent Elkies28.K28R043.datum131.exponent Elkies28.K28R043.datum132.exponent
    Elkies28.K28R043.datum130.root Elkies28.K28R043.datum131.root Elkies28.K28R043.datum132.root
    8747 8748 8749
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum130 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum130 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum130 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum131 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum131 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum131 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum132 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum132 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum132 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8749, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135119) =
      [(8747, 2), (8748, 2), (8749, 2)])

/-- Fully split scalar CSR row 135120, above 90019. -/
theorem row_135120 : ordinaryPi (FullData.A.row (135120 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 90019) := ⟨Elkies28.K28R043.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135120 : Fin 149155) 90019
    Elkies28.K28R043.datum136.translatedRoot Elkies28.K28R043.datum137.translatedRoot Elkies28.K28R043.datum138.translatedRoot
    Elkies28.K28R043.datum136.exponent Elkies28.K28R043.datum137.exponent Elkies28.K28R043.datum138.exponent
    Elkies28.K28R043.datum136.root Elkies28.K28R043.datum137.root Elkies28.K28R043.datum138.root
    8753 8754 8755
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum136 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum136 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum136 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum137 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum137 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum137 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum138 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum138 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum138 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8755, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135120) =
      [(8753, 2), (8754, 2), (8755, 2)])

/-- Fully split scalar CSR row 135121, above 90023. -/
theorem row_135121 : ordinaryPi (FullData.A.row (135121 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 90023) := ⟨Elkies28.K28R043.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135121 : Fin 149155) 90023
    Elkies28.K28R043.datum139.translatedRoot Elkies28.K28R043.datum140.translatedRoot Elkies28.K28R043.datum141.translatedRoot
    Elkies28.K28R043.datum139.exponent Elkies28.K28R043.datum140.exponent Elkies28.K28R043.datum141.exponent
    Elkies28.K28R043.datum139.root Elkies28.K28R043.datum140.root Elkies28.K28R043.datum141.root
    8756 8757 8758
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum139 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum139 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum139 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum140 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum140 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum140 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum141 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum141 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum141 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8758, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135121) =
      [(8756, 2), (8757, 2), (8758, 2)])

/-- Fully split scalar CSR row 135122, above 90247. -/
theorem row_135122 : ordinaryPi (FullData.A.row (135122 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 90247) := ⟨Elkies28.K28R043.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135122 : Fin 149155) 90247
    Elkies28.K28R043.datum159.translatedRoot Elkies28.K28R043.datum160.translatedRoot Elkies28.K28R043.datum161.translatedRoot
    Elkies28.K28R043.datum159.exponent Elkies28.K28R043.datum160.exponent Elkies28.K28R043.datum161.exponent
    Elkies28.K28R043.datum159.root Elkies28.K28R043.datum160.root Elkies28.K28R043.datum161.root
    8776 8777 8778
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum159 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum159 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum159 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum160 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum160 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum160 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum161 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum161 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum161 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8778, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135122) =
      [(8776, 2), (8777, 2), (8778, 2)])

/-- Fully split scalar CSR row 135123, above 90281. -/
theorem row_135123 : ordinaryPi (FullData.A.row (135123 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 90281) := ⟨Elkies28.K28R043.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135123 : Fin 149155) 90281
    Elkies28.K28R043.datum164.translatedRoot Elkies28.K28R043.datum165.translatedRoot Elkies28.K28R043.datum166.translatedRoot
    Elkies28.K28R043.datum164.exponent Elkies28.K28R043.datum165.exponent Elkies28.K28R043.datum166.exponent
    Elkies28.K28R043.datum164.root Elkies28.K28R043.datum165.root Elkies28.K28R043.datum166.root
    8781 8782 8783
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum164 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum164 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum164 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum165 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum165 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum165 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum166 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum166 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum166 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8783, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135123) =
      [(8781, 2), (8782, 2), (8783, 2)])

/-- Fully split scalar CSR row 135124, above 90439. -/
theorem row_135124 : ordinaryPi (FullData.A.row (135124 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 90439) := ⟨Elkies28.K28R043.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135124 : Fin 149155) 90439
    Elkies28.K28R043.datum173.translatedRoot Elkies28.K28R043.datum174.translatedRoot Elkies28.K28R043.datum175.translatedRoot
    Elkies28.K28R043.datum173.exponent Elkies28.K28R043.datum174.exponent Elkies28.K28R043.datum175.exponent
    Elkies28.K28R043.datum173.root Elkies28.K28R043.datum174.root Elkies28.K28R043.datum175.root
    8790 8791 8792
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum173 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum173 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum173 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum174 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum174 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum174 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum175 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum175 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum175 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8792, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135124) =
      [(8790, 2), (8791, 2), (8792, 2)])

/-- Fully split scalar CSR row 135125, above 90473. -/
theorem row_135125 : ordinaryPi (FullData.A.row (135125 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 90473) := ⟨Elkies28.K28R043.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135125 : Fin 149155) 90473
    Elkies28.K28R043.datum176.translatedRoot Elkies28.K28R043.datum177.translatedRoot Elkies28.K28R043.datum178.translatedRoot
    Elkies28.K28R043.datum176.exponent Elkies28.K28R043.datum177.exponent Elkies28.K28R043.datum178.exponent
    Elkies28.K28R043.datum176.root Elkies28.K28R043.datum177.root Elkies28.K28R043.datum178.root
    8793 8794 8795
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum176 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum176 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum176 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum177 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum177 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum177 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum178 ∈ Elkies28.K28C043.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum178 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum178 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8795, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135125) =
      [(8793, 2), (8794, 2), (8795, 2)])

/-- Fully split scalar CSR row 135126, above 90641. -/
theorem row_135126 : ordinaryPi (FullData.A.row (135126 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 90641) := ⟨Elkies28.K28R043.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135126 : Fin 149155) 90641
    Elkies28.K28R043.datum185.translatedRoot Elkies28.K28R043.datum186.translatedRoot Elkies28.K28R043.datum187.translatedRoot
    Elkies28.K28R043.datum185.exponent Elkies28.K28R043.datum186.exponent Elkies28.K28R043.datum187.exponent
    Elkies28.K28R043.datum185.root Elkies28.K28R043.datum186.root Elkies28.K28R043.datum187.root
    8802 8803 8804
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum185 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum185 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum185 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum186 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum186 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum186 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum187 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum187 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum187 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8804, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135126) =
      [(8802, 2), (8803, 2), (8804, 2)])

/-- Fully split scalar CSR row 135127, above 90821. -/
theorem row_135127 : ordinaryPi (FullData.A.row (135127 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 90821) := ⟨Elkies28.K28R043.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135127 : Fin 149155) 90821
    Elkies28.K28R043.datum192.translatedRoot Elkies28.K28R043.datum193.translatedRoot Elkies28.K28R043.datum194.translatedRoot
    Elkies28.K28R043.datum192.exponent Elkies28.K28R043.datum193.exponent Elkies28.K28R043.datum194.exponent
    Elkies28.K28R043.datum192.root Elkies28.K28R043.datum193.root Elkies28.K28R043.datum194.root
    8809 8810 8811
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum192 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum192 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum192 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum193 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum193 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum193 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum194 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum194 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum194 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8811, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135127) =
      [(8809, 2), (8810, 2), (8811, 2)])

/-- Fully split scalar CSR row 135128, above 90833. -/
theorem row_135128 : ordinaryPi (FullData.A.row (135128 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 90833) := ⟨Elkies28.K28R043.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135128 : Fin 149155) 90833
    Elkies28.K28R043.datum195.translatedRoot Elkies28.K28R043.datum196.translatedRoot Elkies28.K28R043.datum197.translatedRoot
    Elkies28.K28R043.datum195.exponent Elkies28.K28R043.datum196.exponent Elkies28.K28R043.datum197.exponent
    Elkies28.K28R043.datum195.root Elkies28.K28R043.datum196.root Elkies28.K28R043.datum197.root
    8812 8813 8814
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum195 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum195 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum195 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8812, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum196 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum196 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum196 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8813, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum197 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum197 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum197 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R043.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R043.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8814, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135128) =
      [(8812, 2), (8813, 2), (8814, 2)])

/-- Fully split scalar CSR row 135129, above 90971. -/
theorem row_135129 : ordinaryPi (FullData.A.row (135129 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 90971) := ⟨Elkies28.K28R044.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135129 : Fin 149155) 90971
    Elkies28.K28R044.datum007.translatedRoot Elkies28.K28R044.datum008.translatedRoot Elkies28.K28R044.datum009.translatedRoot
    Elkies28.K28R044.datum007.exponent Elkies28.K28R044.datum008.exponent Elkies28.K28R044.datum009.exponent
    Elkies28.K28R044.datum007.root Elkies28.K28R044.datum008.root Elkies28.K28R044.datum009.root
    8824 8825 8826
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum007 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum007 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum007 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum008 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum008 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum008 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8825, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum009 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum009 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum009 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8826, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135129) =
      [(8824, 2), (8825, 2), (8826, 2)])

/-- Fully split scalar CSR row 135130, above 91033. -/
theorem row_135130 : ordinaryPi (FullData.A.row (135130 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 91033) := ⟨Elkies28.K28R044.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135130 : Fin 149155) 91033
    Elkies28.K28R044.datum014.translatedRoot Elkies28.K28R044.datum015.translatedRoot Elkies28.K28R044.datum016.translatedRoot
    Elkies28.K28R044.datum014.exponent Elkies28.K28R044.datum015.exponent Elkies28.K28R044.datum016.exponent
    Elkies28.K28R044.datum014.root Elkies28.K28R044.datum015.root Elkies28.K28R044.datum016.root
    8831 8832 8833
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum014 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum014 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum014 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8831, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum015 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum015 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum015 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum016 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum016 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum016 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8833, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135130) =
      [(8831, 2), (8832, 2), (8833, 2)])

/-- Fully split scalar CSR row 135131, above 91127. -/
theorem row_135131 : ordinaryPi (FullData.A.row (135131 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 91127) := ⟨Elkies28.K28R044.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135131 : Fin 149155) 91127
    Elkies28.K28R044.datum021.translatedRoot Elkies28.K28R044.datum022.translatedRoot Elkies28.K28R044.datum023.translatedRoot
    Elkies28.K28R044.datum021.exponent Elkies28.K28R044.datum022.exponent Elkies28.K28R044.datum023.exponent
    Elkies28.K28R044.datum021.root Elkies28.K28R044.datum022.root Elkies28.K28R044.datum023.root
    8838 8839 8840
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum021 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum021 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum021 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum022 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum022 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum022 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum023 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum023 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum023 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8840, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135131) =
      [(8838, 2), (8839, 2), (8840, 2)])

/-- Fully split scalar CSR row 135132, above 91141. -/
theorem row_135132 : ordinaryPi (FullData.A.row (135132 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 91141) := ⟨Elkies28.K28R044.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135132 : Fin 149155) 91141
    Elkies28.K28R044.datum025.translatedRoot Elkies28.K28R044.datum026.translatedRoot Elkies28.K28R044.datum027.translatedRoot
    Elkies28.K28R044.datum025.exponent Elkies28.K28R044.datum026.exponent Elkies28.K28R044.datum027.exponent
    Elkies28.K28R044.datum025.root Elkies28.K28R044.datum026.root Elkies28.K28R044.datum027.root
    8842 8843 8844
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum025 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum025 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum025 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum026 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum026 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum026 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum027 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum027 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum027 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8844, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135132) =
      [(8842, 2), (8843, 2), (8844, 2)])

/-- Fully split scalar CSR row 135133, above 91229. -/
theorem row_135133 : ordinaryPi (FullData.A.row (135133 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 91229) := ⟨Elkies28.K28R044.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135133 : Fin 149155) 91229
    Elkies28.K28R044.datum033.translatedRoot Elkies28.K28R044.datum034.translatedRoot Elkies28.K28R044.datum035.translatedRoot
    Elkies28.K28R044.datum033.exponent Elkies28.K28R044.datum034.exponent Elkies28.K28R044.datum035.exponent
    Elkies28.K28R044.datum033.root Elkies28.K28R044.datum034.root Elkies28.K28R044.datum035.root
    8850 8851 8852
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum033 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum033 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum033 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum034 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum034 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum034 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum035 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum035 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum035 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8852, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135133) =
      [(8850, 2), (8851, 2), (8852, 2)])

/-- Fully split scalar CSR row 135134, above 91283. -/
theorem row_135134 : ordinaryPi (FullData.A.row (135134 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 91283) := ⟨Elkies28.K28R044.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135134 : Fin 149155) 91283
    Elkies28.K28R044.datum039.translatedRoot Elkies28.K28R044.datum040.translatedRoot Elkies28.K28R044.datum041.translatedRoot
    Elkies28.K28R044.datum039.exponent Elkies28.K28R044.datum040.exponent Elkies28.K28R044.datum041.exponent
    Elkies28.K28R044.datum039.root Elkies28.K28R044.datum040.root Elkies28.K28R044.datum041.root
    8856 8857 8858
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum039 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum039 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum039 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8856, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum040 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum040 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum040 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum041 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum041 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum041 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8858, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135134) =
      [(8856, 2), (8857, 2), (8858, 2)])

/-- Fully split scalar CSR row 135135, above 91367. -/
theorem row_135135 : ordinaryPi (FullData.A.row (135135 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 91367) := ⟨Elkies28.K28R044.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135135 : Fin 149155) 91367
    Elkies28.K28R044.datum045.translatedRoot Elkies28.K28R044.datum046.translatedRoot Elkies28.K28R044.datum047.translatedRoot
    Elkies28.K28R044.datum045.exponent Elkies28.K28R044.datum046.exponent Elkies28.K28R044.datum047.exponent
    Elkies28.K28R044.datum045.root Elkies28.K28R044.datum046.root Elkies28.K28R044.datum047.root
    8862 8863 8864
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum045 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum045 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum045 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum046 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum046 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum046 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum047 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum047 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum047 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8864, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135135) =
      [(8862, 2), (8863, 2), (8864, 2)])

/-- Fully split scalar CSR row 135136, above 91513. -/
theorem row_135136 : ordinaryPi (FullData.A.row (135136 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 91513) := ⟨Elkies28.K28R044.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135136 : Fin 149155) 91513
    Elkies28.K28R044.datum056.translatedRoot Elkies28.K28R044.datum057.translatedRoot Elkies28.K28R044.datum058.translatedRoot
    Elkies28.K28R044.datum056.exponent Elkies28.K28R044.datum057.exponent Elkies28.K28R044.datum058.exponent
    Elkies28.K28R044.datum056.root Elkies28.K28R044.datum057.root Elkies28.K28R044.datum058.root
    8873 8874 8875
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum056 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum056 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum056 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum057 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum057 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum057 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum058 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum058 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum058 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8875, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135136) =
      [(8873, 2), (8874, 2), (8875, 2)])

/-- Fully split scalar CSR row 135137, above 91573. -/
theorem row_135137 : ordinaryPi (FullData.A.row (135137 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 91573) := ⟨Elkies28.K28R044.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135137 : Fin 149155) 91573
    Elkies28.K28R044.datum061.translatedRoot Elkies28.K28R044.datum062.translatedRoot Elkies28.K28R044.datum063.translatedRoot
    Elkies28.K28R044.datum061.exponent Elkies28.K28R044.datum062.exponent Elkies28.K28R044.datum063.exponent
    Elkies28.K28R044.datum061.root Elkies28.K28R044.datum062.root Elkies28.K28R044.datum063.root
    8878 8879 8880
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum061 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum061 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum061 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum062 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum062 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum062 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum063 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum063 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum063 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8880, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135137) =
      [(8878, 2), (8879, 2), (8880, 2)])

/-- Fully split scalar CSR row 135138, above 91691. -/
theorem row_135138 : ordinaryPi (FullData.A.row (135138 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 91691) := ⟨Elkies28.K28R044.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135138 : Fin 149155) 91691
    Elkies28.K28R044.datum069.translatedRoot Elkies28.K28R044.datum070.translatedRoot Elkies28.K28R044.datum071.translatedRoot
    Elkies28.K28R044.datum069.exponent Elkies28.K28R044.datum070.exponent Elkies28.K28R044.datum071.exponent
    Elkies28.K28R044.datum069.root Elkies28.K28R044.datum070.root Elkies28.K28R044.datum071.root
    8886 8887 8888
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum069 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum069 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum069 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8886, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum070 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum070 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum070 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum071 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum071 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum071 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8888, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135138) =
      [(8886, 2), (8887, 2), (8888, 2)])

/-- Fully split scalar CSR row 135139, above 91823. -/
theorem row_135139 : ordinaryPi (FullData.A.row (135139 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 91823) := ⟨Elkies28.K28R044.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135139 : Fin 149155) 91823
    Elkies28.K28R044.datum080.translatedRoot Elkies28.K28R044.datum081.translatedRoot Elkies28.K28R044.datum082.translatedRoot
    Elkies28.K28R044.datum080.exponent Elkies28.K28R044.datum081.exponent Elkies28.K28R044.datum082.exponent
    Elkies28.K28R044.datum080.root Elkies28.K28R044.datum081.root Elkies28.K28R044.datum082.root
    8897 8898 8899
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum080 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum080 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum080 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum081 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum081 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum081 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8898, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum082 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum082 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum082 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8899, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135139) =
      [(8897, 2), (8898, 2), (8899, 2)])

/-- Fully split scalar CSR row 135140, above 91841. -/
theorem row_135140 : ordinaryPi (FullData.A.row (135140 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 91841) := ⟨Elkies28.K28R044.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135140 : Fin 149155) 91841
    Elkies28.K28R044.datum084.translatedRoot Elkies28.K28R044.datum085.translatedRoot Elkies28.K28R044.datum086.translatedRoot
    Elkies28.K28R044.datum084.exponent Elkies28.K28R044.datum085.exponent Elkies28.K28R044.datum086.exponent
    Elkies28.K28R044.datum084.root Elkies28.K28R044.datum085.root Elkies28.K28R044.datum086.root
    8901 8902 8903
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum084 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum084 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum084 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum085 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum085 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum085 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum086 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum086 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum086 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8903, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135140) =
      [(8901, 2), (8902, 2), (8903, 2)])

/-- Fully split scalar CSR row 135141, above 91967. -/
theorem row_135141 : ordinaryPi (FullData.A.row (135141 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 91967) := ⟨Elkies28.K28R044.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135141 : Fin 149155) 91967
    Elkies28.K28R044.datum094.translatedRoot Elkies28.K28R044.datum095.translatedRoot Elkies28.K28R044.datum096.translatedRoot
    Elkies28.K28R044.datum094.exponent Elkies28.K28R044.datum095.exponent Elkies28.K28R044.datum096.exponent
    Elkies28.K28R044.datum094.root Elkies28.K28R044.datum095.root Elkies28.K28R044.datum096.root
    8911 8912 8913
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum094 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum094 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum094 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum095 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum095 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum095 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum096 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum096 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum096 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8913, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135141) =
      [(8911, 2), (8912, 2), (8913, 2)])

/-- Fully split scalar CSR row 135142, above 92009. -/
theorem row_135142 : ordinaryPi (FullData.A.row (135142 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 92009) := ⟨Elkies28.K28R044.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135142 : Fin 149155) 92009
    Elkies28.K28R044.datum098.translatedRoot Elkies28.K28R044.datum099.translatedRoot Elkies28.K28R044.datum100.translatedRoot
    Elkies28.K28R044.datum098.exponent Elkies28.K28R044.datum099.exponent Elkies28.K28R044.datum100.exponent
    Elkies28.K28R044.datum098.root Elkies28.K28R044.datum099.root Elkies28.K28R044.datum100.root
    8915 8916 8917
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum098 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum098 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum098 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum099 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum099 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum099 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum100 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum100 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum100 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8917, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135142) =
      [(8915, 2), (8916, 2), (8917, 2)])

/-- Fully split scalar CSR row 135143, above 92269. -/
theorem row_135143 : ordinaryPi (FullData.A.row (135143 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 92269) := ⟨Elkies28.K28R044.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135143 : Fin 149155) 92269
    Elkies28.K28R044.datum117.translatedRoot Elkies28.K28R044.datum118.translatedRoot Elkies28.K28R044.datum119.translatedRoot
    Elkies28.K28R044.datum117.exponent Elkies28.K28R044.datum118.exponent Elkies28.K28R044.datum119.exponent
    Elkies28.K28R044.datum117.root Elkies28.K28R044.datum118.root Elkies28.K28R044.datum119.root
    8934 8935 8936
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum117 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum117 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum117 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum118 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum118 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum118 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum119 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum119 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum119 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8936, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135143) =
      [(8934, 2), (8935, 2), (8936, 2)])

/-- Fully split scalar CSR row 135144, above 92317. -/
theorem row_135144 : ordinaryPi (FullData.A.row (135144 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 92317) := ⟨Elkies28.K28R044.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135144 : Fin 149155) 92317
    Elkies28.K28R044.datum120.translatedRoot Elkies28.K28R044.datum121.translatedRoot Elkies28.K28R044.datum122.translatedRoot
    Elkies28.K28R044.datum120.exponent Elkies28.K28R044.datum121.exponent Elkies28.K28R044.datum122.exponent
    Elkies28.K28R044.datum120.root Elkies28.K28R044.datum121.root Elkies28.K28R044.datum122.root
    8937 8938 8939
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum120 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum120 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum120 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum121 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum121 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum121 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8938, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum122 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum122 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum122 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8939, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135144) =
      [(8937, 2), (8938, 2), (8939, 2)])

/-- Fully split scalar CSR row 135145, above 92333. -/
theorem row_135145 : ordinaryPi (FullData.A.row (135145 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 92333) := ⟨Elkies28.K28R044.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135145 : Fin 149155) 92333
    Elkies28.K28R044.datum123.translatedRoot Elkies28.K28R044.datum124.translatedRoot Elkies28.K28R044.datum125.translatedRoot
    Elkies28.K28R044.datum123.exponent Elkies28.K28R044.datum124.exponent Elkies28.K28R044.datum125.exponent
    Elkies28.K28R044.datum123.root Elkies28.K28R044.datum124.root Elkies28.K28R044.datum125.root
    8940 8941 8942
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum123 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum123 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum123 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum124 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum124 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum124 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8941, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum125 ∈ Elkies28.K28C044.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum125 ∈ Elkies28.K28T00N005.rawData := by
        rw [Elkies28.K28T00N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum125 ∈ Elkies28.K28T01N000.rawData := by
        rw [Elkies28.K28T01N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨8942, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135145) =
      [(8940, 2), (8941, 2), (8942, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
