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
/-- Fully split scalar CSR row 147246, above 1041121. -/
theorem row_147246 : ordinaryPi (FullData.A.row (147246 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1041121) := ⟨Elkies28.K28Z033.datum982.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147246 : Fin 149155) 1041121
    Elkies28.K28Z033.datum982.translatedRoot Elkies28.K28Z033.datum983.translatedRoot Elkies28.K28Z033.datum984.translatedRoot
    Elkies28.K28Z033.datum982.exponent Elkies28.K28Z033.datum983.exponent Elkies28.K28Z033.datum984.exponent
    Elkies28.K28Z033.datum982.root Elkies28.K28Z033.datum983.root Elkies28.K28Z033.datum984.root
    81399 81400 81401
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum982 ∈ Elkies28.K28C406.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum982 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum982 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum982 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum982 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum983 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum983 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum983 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum983 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum983 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum984 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum984 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum984 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum984 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum984 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81401, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147246) =
      [(81399, 2), (81400, 2), (81401, 2)])

/-- Fully split scalar CSR row 147247, above 1041127. -/
theorem row_147247 : ordinaryPi (FullData.A.row (147247 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1041127) := ⟨Elkies28.K28Z033.datum985.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147247 : Fin 149155) 1041127
    Elkies28.K28Z033.datum985.translatedRoot Elkies28.K28Z033.datum986.translatedRoot Elkies28.K28Z033.datum987.translatedRoot
    Elkies28.K28Z033.datum985.exponent Elkies28.K28Z033.datum986.exponent Elkies28.K28Z033.datum987.exponent
    Elkies28.K28Z033.datum985.root Elkies28.K28Z033.datum986.root Elkies28.K28Z033.datum987.root
    81402 81403 81404
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum985 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum985 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum985 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum985 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum985 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum986 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum986 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum986 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum987 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum987 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum987 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81404, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147247) =
      [(81402, 2), (81403, 2), (81404, 2)])

/-- Fully split scalar CSR row 147248, above 1041149. -/
theorem row_147248 : ordinaryPi (FullData.A.row (147248 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1041149) := ⟨Elkies28.K28Z033.datum989.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147248 : Fin 149155) 1041149
    Elkies28.K28Z033.datum989.translatedRoot Elkies28.K28Z033.datum990.translatedRoot Elkies28.K28Z033.datum991.translatedRoot
    Elkies28.K28Z033.datum989.exponent Elkies28.K28Z033.datum990.exponent Elkies28.K28Z033.datum991.exponent
    Elkies28.K28Z033.datum989.root Elkies28.K28Z033.datum990.root Elkies28.K28Z033.datum991.root
    81406 81407 81408
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum989 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum989 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum989 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum989 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum989 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum990 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum990 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum990 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum990 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum990 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum991 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum991 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum991 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum991 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum991 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81408, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147248) =
      [(81406, 2), (81407, 2), (81408, 2)])

/-- Fully split scalar CSR row 147249, above 1041167. -/
theorem row_147249 : ordinaryPi (FullData.A.row (147249 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1041167) := ⟨Elkies28.K28Z033.datum993.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147249 : Fin 149155) 1041167
    Elkies28.K28Z033.datum993.translatedRoot Elkies28.K28Z033.datum994.translatedRoot Elkies28.K28Z033.datum995.translatedRoot
    Elkies28.K28Z033.datum993.exponent Elkies28.K28Z033.datum994.exponent Elkies28.K28Z033.datum995.exponent
    Elkies28.K28Z033.datum993.root Elkies28.K28Z033.datum994.root Elkies28.K28Z033.datum995.root
    81410 81411 81412
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum993 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum993 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum993 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum994 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum994 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum994 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum995 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum995 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum995 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum995 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum995 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81412, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147249) =
      [(81410, 2), (81411, 2), (81412, 2)])

/-- Fully split scalar CSR row 147250, above 1041283. -/
theorem row_147250 : ordinaryPi (FullData.A.row (147250 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1041283) := ⟨Elkies28.K28Z033.datum998.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147250 : Fin 149155) 1041283
    Elkies28.K28Z033.datum998.translatedRoot Elkies28.K28Z033.datum999.translatedRoot Elkies28.K28Z034.datum000.translatedRoot
    Elkies28.K28Z033.datum998.exponent Elkies28.K28Z033.datum999.exponent Elkies28.K28Z034.datum000.exponent
    Elkies28.K28Z033.datum998.root Elkies28.K28Z033.datum999.root Elkies28.K28Z034.datum000.root
    81415 81416 81417
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum998 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum998 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum998 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum999 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum999 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum999 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum000 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum000 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum000 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81417, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147250) =
      [(81415, 2), (81416, 2), (81417, 2)])

/-- Fully split scalar CSR row 147251, above 1041311. -/
theorem row_147251 : ordinaryPi (FullData.A.row (147251 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1041311) := ⟨Elkies28.K28Z034.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147251 : Fin 149155) 1041311
    Elkies28.K28Z034.datum002.translatedRoot Elkies28.K28Z034.datum003.translatedRoot Elkies28.K28Z034.datum004.translatedRoot
    Elkies28.K28Z034.datum002.exponent Elkies28.K28Z034.datum003.exponent Elkies28.K28Z034.datum004.exponent
    Elkies28.K28Z034.datum002.root Elkies28.K28Z034.datum003.root Elkies28.K28Z034.datum004.root
    81419 81420 81421
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum002 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum002 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum002 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum003 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum003 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum003 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum004 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum004 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum004 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81421, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147251) =
      [(81419, 2), (81420, 2), (81421, 2)])

/-- Fully split scalar CSR row 147252, above 1041317. -/
theorem row_147252 : ordinaryPi (FullData.A.row (147252 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1041317) := ⟨Elkies28.K28Z034.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147252 : Fin 149155) 1041317
    Elkies28.K28Z034.datum005.translatedRoot Elkies28.K28Z034.datum006.translatedRoot Elkies28.K28Z034.datum007.translatedRoot
    Elkies28.K28Z034.datum005.exponent Elkies28.K28Z034.datum006.exponent Elkies28.K28Z034.datum007.exponent
    Elkies28.K28Z034.datum005.root Elkies28.K28Z034.datum006.root Elkies28.K28Z034.datum007.root
    81422 81423 81424
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum005 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum005 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum005 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81422, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum006 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum006 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum006 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum007 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum007 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum007 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81424, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147252) =
      [(81422, 2), (81423, 2), (81424, 2)])

/-- Fully split scalar CSR row 147253, above 1041373. -/
theorem row_147253 : ordinaryPi (FullData.A.row (147253 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1041373) := ⟨Elkies28.K28Z034.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147253 : Fin 149155) 1041373
    Elkies28.K28Z034.datum009.translatedRoot Elkies28.K28Z034.datum010.translatedRoot Elkies28.K28Z034.datum011.translatedRoot
    Elkies28.K28Z034.datum009.exponent Elkies28.K28Z034.datum010.exponent Elkies28.K28Z034.datum011.exponent
    Elkies28.K28Z034.datum009.root Elkies28.K28Z034.datum010.root Elkies28.K28Z034.datum011.root
    81426 81427 81428
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum009 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum009 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum009 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum010 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum010 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum010 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum011 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum011 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum011 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81428, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147253) =
      [(81426, 2), (81427, 2), (81428, 2)])

/-- Fully split scalar CSR row 147254, above 1041449. -/
theorem row_147254 : ordinaryPi (FullData.A.row (147254 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1041449) := ⟨Elkies28.K28Z034.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147254 : Fin 149155) 1041449
    Elkies28.K28Z034.datum012.translatedRoot Elkies28.K28Z034.datum013.translatedRoot Elkies28.K28Z034.datum014.translatedRoot
    Elkies28.K28Z034.datum012.exponent Elkies28.K28Z034.datum013.exponent Elkies28.K28Z034.datum014.exponent
    Elkies28.K28Z034.datum012.root Elkies28.K28Z034.datum013.root Elkies28.K28Z034.datum014.root
    81429 81430 81431
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum012 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum012 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum012 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum013 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum013 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum013 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum014 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum014 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum014 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81431, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147254) =
      [(81429, 2), (81430, 2), (81431, 2)])

/-- Fully split scalar CSR row 147255, above 1041461. -/
theorem row_147255 : ordinaryPi (FullData.A.row (147255 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1041461) := ⟨Elkies28.K28Z034.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147255 : Fin 149155) 1041461
    Elkies28.K28Z034.datum015.translatedRoot Elkies28.K28Z034.datum016.translatedRoot Elkies28.K28Z034.datum017.translatedRoot
    Elkies28.K28Z034.datum015.exponent Elkies28.K28Z034.datum016.exponent Elkies28.K28Z034.datum017.exponent
    Elkies28.K28Z034.datum015.root Elkies28.K28Z034.datum016.root Elkies28.K28Z034.datum017.root
    81432 81433 81434
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum015 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum015 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum015 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum016 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum016 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum016 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81433, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum017 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum017 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum017 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81434, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147255) =
      [(81432, 2), (81433, 2), (81434, 2)])

/-- Fully split scalar CSR row 147256, above 1041511. -/
theorem row_147256 : ordinaryPi (FullData.A.row (147256 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1041511) := ⟨Elkies28.K28Z034.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147256 : Fin 149155) 1041511
    Elkies28.K28Z034.datum019.translatedRoot Elkies28.K28Z034.datum020.translatedRoot Elkies28.K28Z034.datum021.translatedRoot
    Elkies28.K28Z034.datum019.exponent Elkies28.K28Z034.datum020.exponent Elkies28.K28Z034.datum021.exponent
    Elkies28.K28Z034.datum019.root Elkies28.K28Z034.datum020.root Elkies28.K28Z034.datum021.root
    81436 81437 81438
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum019 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum019 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum019 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum020 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum020 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum020 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum021 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum021 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum021 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81438, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147256) =
      [(81436, 2), (81437, 2), (81438, 2)])

/-- Fully split scalar CSR row 147257, above 1041517. -/
theorem row_147257 : ordinaryPi (FullData.A.row (147257 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1041517) := ⟨Elkies28.K28Z034.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147257 : Fin 149155) 1041517
    Elkies28.K28Z034.datum022.translatedRoot Elkies28.K28Z034.datum023.translatedRoot Elkies28.K28Z034.datum024.translatedRoot
    Elkies28.K28Z034.datum022.exponent Elkies28.K28Z034.datum023.exponent Elkies28.K28Z034.datum024.exponent
    Elkies28.K28Z034.datum022.root Elkies28.K28Z034.datum023.root Elkies28.K28Z034.datum024.root
    81439 81440 81441
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum022 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum022 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum022 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum023 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum023 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum023 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum024 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum024 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum024 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81441, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147257) =
      [(81439, 2), (81440, 2), (81441, 2)])

/-- Fully split scalar CSR row 147258, above 1041571. -/
theorem row_147258 : ordinaryPi (FullData.A.row (147258 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1041571) := ⟨Elkies28.K28Z034.datum027.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147258 : Fin 149155) 1041571
    Elkies28.K28Z034.datum027.translatedRoot Elkies28.K28Z034.datum028.translatedRoot Elkies28.K28Z034.datum029.translatedRoot
    Elkies28.K28Z034.datum027.exponent Elkies28.K28Z034.datum028.exponent Elkies28.K28Z034.datum029.exponent
    Elkies28.K28Z034.datum027.root Elkies28.K28Z034.datum028.root Elkies28.K28Z034.datum029.root
    81444 81445 81446
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum027 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum027 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum027 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum028 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum028 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum028 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum029 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum029 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum029 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81446, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147258) =
      [(81444, 2), (81445, 2), (81446, 2)])

/-- Fully split scalar CSR row 147259, above 1041671. -/
theorem row_147259 : ordinaryPi (FullData.A.row (147259 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1041671) := ⟨Elkies28.K28Z034.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147259 : Fin 149155) 1041671
    Elkies28.K28Z034.datum033.translatedRoot Elkies28.K28Z034.datum034.translatedRoot Elkies28.K28Z034.datum035.translatedRoot
    Elkies28.K28Z034.datum033.exponent Elkies28.K28Z034.datum034.exponent Elkies28.K28Z034.datum035.exponent
    Elkies28.K28Z034.datum033.root Elkies28.K28Z034.datum034.root Elkies28.K28Z034.datum035.root
    81450 81451 81452
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum033 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum033 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum033 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum034 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum034 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum034 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum035 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum035 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum035 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81452, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147259) =
      [(81450, 2), (81451, 2), (81452, 2)])

/-- Fully split scalar CSR row 147260, above 1041673. -/
theorem row_147260 : ordinaryPi (FullData.A.row (147260 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1041673) := ⟨Elkies28.K28Z034.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147260 : Fin 149155) 1041673
    Elkies28.K28Z034.datum036.translatedRoot Elkies28.K28Z034.datum037.translatedRoot Elkies28.K28Z034.datum038.translatedRoot
    Elkies28.K28Z034.datum036.exponent Elkies28.K28Z034.datum037.exponent Elkies28.K28Z034.datum038.exponent
    Elkies28.K28Z034.datum036.root Elkies28.K28Z034.datum037.root Elkies28.K28Z034.datum038.root
    81453 81454 81455
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum036 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum036 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum036 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum037 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum037 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum037 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum038 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum038 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum038 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81455, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147260) =
      [(81453, 2), (81454, 2), (81455, 2)])

/-- Fully split scalar CSR row 147261, above 1041701. -/
theorem row_147261 : ordinaryPi (FullData.A.row (147261 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1041701) := ⟨Elkies28.K28Z034.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147261 : Fin 149155) 1041701
    Elkies28.K28Z034.datum039.translatedRoot Elkies28.K28Z034.datum040.translatedRoot Elkies28.K28Z034.datum041.translatedRoot
    Elkies28.K28Z034.datum039.exponent Elkies28.K28Z034.datum040.exponent Elkies28.K28Z034.datum041.exponent
    Elkies28.K28Z034.datum039.root Elkies28.K28Z034.datum040.root Elkies28.K28Z034.datum041.root
    81456 81457 81458
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum039 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum039 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum039 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum040 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum040 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum040 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum041 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum041 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum041 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81458, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147261) =
      [(81456, 2), (81457, 2), (81458, 2)])

/-- Fully split scalar CSR row 147262, above 1041857. -/
theorem row_147262 : ordinaryPi (FullData.A.row (147262 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1041857) := ⟨Elkies28.K28Z034.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147262 : Fin 149155) 1041857
    Elkies28.K28Z034.datum048.translatedRoot Elkies28.K28Z034.datum049.translatedRoot Elkies28.K28Z034.datum050.translatedRoot
    Elkies28.K28Z034.datum048.exponent Elkies28.K28Z034.datum049.exponent Elkies28.K28Z034.datum050.exponent
    Elkies28.K28Z034.datum048.root Elkies28.K28Z034.datum049.root Elkies28.K28Z034.datum050.root
    81465 81466 81467
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum048 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum048 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum048 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum049 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum049 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum049 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum050 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum050 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum050 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81467, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147262) =
      [(81465, 2), (81466, 2), (81467, 2)])

/-- Fully split scalar CSR row 147263, above 1041869. -/
theorem row_147263 : ordinaryPi (FullData.A.row (147263 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1041869) := ⟨Elkies28.K28Z034.datum052.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147263 : Fin 149155) 1041869
    Elkies28.K28Z034.datum052.translatedRoot Elkies28.K28Z034.datum053.translatedRoot Elkies28.K28Z034.datum054.translatedRoot
    Elkies28.K28Z034.datum052.exponent Elkies28.K28Z034.datum053.exponent Elkies28.K28Z034.datum054.exponent
    Elkies28.K28Z034.datum052.root Elkies28.K28Z034.datum053.root Elkies28.K28Z034.datum054.root
    81469 81470 81471
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum052 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum052 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum052 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum053 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum053 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum053 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81470, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum054 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum054 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum054 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81471, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147263) =
      [(81469, 2), (81470, 2), (81471, 2)])

/-- Fully split scalar CSR row 147264, above 1041907. -/
theorem row_147264 : ordinaryPi (FullData.A.row (147264 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1041907) := ⟨Elkies28.K28Z034.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147264 : Fin 149155) 1041907
    Elkies28.K28Z034.datum056.translatedRoot Elkies28.K28Z034.datum057.translatedRoot Elkies28.K28Z034.datum058.translatedRoot
    Elkies28.K28Z034.datum056.exponent Elkies28.K28Z034.datum057.exponent Elkies28.K28Z034.datum058.exponent
    Elkies28.K28Z034.datum056.root Elkies28.K28Z034.datum057.root Elkies28.K28Z034.datum058.root
    81473 81474 81475
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum056 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum056 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum056 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum057 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum057 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum057 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum058 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum058 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum058 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81475, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147264) =
      [(81473, 2), (81474, 2), (81475, 2)])

/-- Fully split scalar CSR row 147265, above 1042039. -/
theorem row_147265 : ordinaryPi (FullData.A.row (147265 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1042039) := ⟨Elkies28.K28Z034.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147265 : Fin 149155) 1042039
    Elkies28.K28Z034.datum064.translatedRoot Elkies28.K28Z034.datum065.translatedRoot Elkies28.K28Z034.datum066.translatedRoot
    Elkies28.K28Z034.datum064.exponent Elkies28.K28Z034.datum065.exponent Elkies28.K28Z034.datum066.exponent
    Elkies28.K28Z034.datum064.root Elkies28.K28Z034.datum065.root Elkies28.K28Z034.datum066.root
    81481 81482 81483
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum064 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum064 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum064 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum065 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum065 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum065 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum066 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum066 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum066 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81483, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147265) =
      [(81481, 2), (81482, 2), (81483, 2)])

/-- Fully split scalar CSR row 147266, above 1042043. -/
theorem row_147266 : ordinaryPi (FullData.A.row (147266 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1042043) := ⟨Elkies28.K28Z034.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147266 : Fin 149155) 1042043
    Elkies28.K28Z034.datum067.translatedRoot Elkies28.K28Z034.datum068.translatedRoot Elkies28.K28Z034.datum069.translatedRoot
    Elkies28.K28Z034.datum067.exponent Elkies28.K28Z034.datum068.exponent Elkies28.K28Z034.datum069.exponent
    Elkies28.K28Z034.datum067.root Elkies28.K28Z034.datum068.root Elkies28.K28Z034.datum069.root
    81484 81485 81486
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum067 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum067 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum067 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum068 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum068 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum068 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum069 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum069 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum069 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81486, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147266) =
      [(81484, 2), (81485, 2), (81486, 2)])

/-- Fully split scalar CSR row 147267, above 1042187. -/
theorem row_147267 : ordinaryPi (FullData.A.row (147267 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1042187) := ⟨Elkies28.K28Z034.datum077.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147267 : Fin 149155) 1042187
    Elkies28.K28Z034.datum077.translatedRoot Elkies28.K28Z034.datum078.translatedRoot Elkies28.K28Z034.datum079.translatedRoot
    Elkies28.K28Z034.datum077.exponent Elkies28.K28Z034.datum078.exponent Elkies28.K28Z034.datum079.exponent
    Elkies28.K28Z034.datum077.root Elkies28.K28Z034.datum078.root Elkies28.K28Z034.datum079.root
    81494 81495 81496
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum077 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum077 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum077 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum078 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum078 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum078 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum079 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum079 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum079 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81496, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147267) =
      [(81494, 2), (81495, 2), (81496, 2)])

/-- Fully split scalar CSR row 147268, above 1042193. -/
theorem row_147268 : ordinaryPi (FullData.A.row (147268 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1042193) := ⟨Elkies28.K28Z034.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147268 : Fin 149155) 1042193
    Elkies28.K28Z034.datum080.translatedRoot Elkies28.K28Z034.datum081.translatedRoot Elkies28.K28Z034.datum082.translatedRoot
    Elkies28.K28Z034.datum080.exponent Elkies28.K28Z034.datum081.exponent Elkies28.K28Z034.datum082.exponent
    Elkies28.K28Z034.datum080.root Elkies28.K28Z034.datum081.root Elkies28.K28Z034.datum082.root
    81497 81498 81499
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum080 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum080 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum080 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81497, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum081 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum081 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum081 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum082 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum082 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum082 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81499, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147268) =
      [(81497, 2), (81498, 2), (81499, 2)])

/-- Fully split scalar CSR row 147269, above 1042243. -/
theorem row_147269 : ordinaryPi (FullData.A.row (147269 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1042243) := ⟨Elkies28.K28Z034.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147269 : Fin 149155) 1042243
    Elkies28.K28Z034.datum084.translatedRoot Elkies28.K28Z034.datum085.translatedRoot Elkies28.K28Z034.datum086.translatedRoot
    Elkies28.K28Z034.datum084.exponent Elkies28.K28Z034.datum085.exponent Elkies28.K28Z034.datum086.exponent
    Elkies28.K28Z034.datum084.root Elkies28.K28Z034.datum085.root Elkies28.K28Z034.datum086.root
    81501 81502 81503
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum084 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum084 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum084 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum085 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum085 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum085 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum086 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum086 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum086 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81503, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147269) =
      [(81501, 2), (81502, 2), (81503, 2)])

/-- Fully split scalar CSR row 147270, above 1042373. -/
theorem row_147270 : ordinaryPi (FullData.A.row (147270 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1042373) := ⟨Elkies28.K28Z034.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147270 : Fin 149155) 1042373
    Elkies28.K28Z034.datum093.translatedRoot Elkies28.K28Z034.datum094.translatedRoot Elkies28.K28Z034.datum095.translatedRoot
    Elkies28.K28Z034.datum093.exponent Elkies28.K28Z034.datum094.exponent Elkies28.K28Z034.datum095.exponent
    Elkies28.K28Z034.datum093.root Elkies28.K28Z034.datum094.root Elkies28.K28Z034.datum095.root
    81510 81511 81512
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum093 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum093 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum093 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum094 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum094 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum094 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum095 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum095 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum095 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81512, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147270) =
      [(81510, 2), (81511, 2), (81512, 2)])

/-- Fully split scalar CSR row 147271, above 1042399. -/
theorem row_147271 : ordinaryPi (FullData.A.row (147271 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1042399) := ⟨Elkies28.K28Z034.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147271 : Fin 149155) 1042399
    Elkies28.K28Z034.datum097.translatedRoot Elkies28.K28Z034.datum098.translatedRoot Elkies28.K28Z034.datum099.translatedRoot
    Elkies28.K28Z034.datum097.exponent Elkies28.K28Z034.datum098.exponent Elkies28.K28Z034.datum099.exponent
    Elkies28.K28Z034.datum097.root Elkies28.K28Z034.datum098.root Elkies28.K28Z034.datum099.root
    81514 81515 81516
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum097 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum097 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum097 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum098 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum098 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum098 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum099 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum099 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum099 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81516, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147271) =
      [(81514, 2), (81515, 2), (81516, 2)])

/-- Fully split scalar CSR row 147272, above 1042577. -/
theorem row_147272 : ordinaryPi (FullData.A.row (147272 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1042577) := ⟨Elkies28.K28Z034.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147272 : Fin 149155) 1042577
    Elkies28.K28Z034.datum106.translatedRoot Elkies28.K28Z034.datum107.translatedRoot Elkies28.K28Z034.datum108.translatedRoot
    Elkies28.K28Z034.datum106.exponent Elkies28.K28Z034.datum107.exponent Elkies28.K28Z034.datum108.exponent
    Elkies28.K28Z034.datum106.root Elkies28.K28Z034.datum107.root Elkies28.K28Z034.datum108.root
    81523 81524 81525
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum106 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum106 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum106 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum107 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum107 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum107 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum108 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum108 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum108 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81525, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147272) =
      [(81523, 2), (81524, 2), (81525, 2)])

/-- Fully split scalar CSR row 147273, above 1042597. -/
theorem row_147273 : ordinaryPi (FullData.A.row (147273 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1042597) := ⟨Elkies28.K28Z034.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147273 : Fin 149155) 1042597
    Elkies28.K28Z034.datum109.translatedRoot Elkies28.K28Z034.datum110.translatedRoot Elkies28.K28Z034.datum111.translatedRoot
    Elkies28.K28Z034.datum109.exponent Elkies28.K28Z034.datum110.exponent Elkies28.K28Z034.datum111.exponent
    Elkies28.K28Z034.datum109.root Elkies28.K28Z034.datum110.root Elkies28.K28Z034.datum111.root
    81526 81527 81528
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum109 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum109 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum109 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum110 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum110 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum110 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum111 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum111 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum111 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81528, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147273) =
      [(81526, 2), (81527, 2), (81528, 2)])

/-- Fully split scalar CSR row 147274, above 1042703. -/
theorem row_147274 : ordinaryPi (FullData.A.row (147274 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1042703) := ⟨Elkies28.K28Z034.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147274 : Fin 149155) 1042703
    Elkies28.K28Z034.datum120.translatedRoot Elkies28.K28Z034.datum121.translatedRoot Elkies28.K28Z034.datum122.translatedRoot
    Elkies28.K28Z034.datum120.exponent Elkies28.K28Z034.datum121.exponent Elkies28.K28Z034.datum122.exponent
    Elkies28.K28Z034.datum120.root Elkies28.K28Z034.datum121.root Elkies28.K28Z034.datum122.root
    81537 81538 81539
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum120 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum120 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum120 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum121 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum121 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum121 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum122 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum122 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum122 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81539, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147274) =
      [(81537, 2), (81538, 2), (81539, 2)])

/-- Fully split scalar CSR row 147275, above 1043177. -/
theorem row_147275 : ordinaryPi (FullData.A.row (147275 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1043177) := ⟨Elkies28.K28Z034.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147275 : Fin 149155) 1043177
    Elkies28.K28Z034.datum139.translatedRoot Elkies28.K28Z034.datum140.translatedRoot Elkies28.K28Z034.datum141.translatedRoot
    Elkies28.K28Z034.datum139.exponent Elkies28.K28Z034.datum140.exponent Elkies28.K28Z034.datum141.exponent
    Elkies28.K28Z034.datum139.root Elkies28.K28Z034.datum140.root Elkies28.K28Z034.datum141.root
    81556 81557 81558
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum139 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum139 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum139 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum140 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum140 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum140 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum141 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum141 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum141 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81558, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147275) =
      [(81556, 2), (81557, 2), (81558, 2)])

/-- Fully split scalar CSR row 147276, above 1043191. -/
theorem row_147276 : ordinaryPi (FullData.A.row (147276 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1043191) := ⟨Elkies28.K28Z034.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147276 : Fin 149155) 1043191
    Elkies28.K28Z034.datum142.translatedRoot Elkies28.K28Z034.datum143.translatedRoot Elkies28.K28Z034.datum144.translatedRoot
    Elkies28.K28Z034.datum142.exponent Elkies28.K28Z034.datum143.exponent Elkies28.K28Z034.datum144.exponent
    Elkies28.K28Z034.datum142.root Elkies28.K28Z034.datum143.root Elkies28.K28Z034.datum144.root
    81559 81560 81561
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum142 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum142 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum142 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum143 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum143 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum143 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum144 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum144 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum144 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81561, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147276) =
      [(81559, 2), (81560, 2), (81561, 2)])

/-- Fully split scalar CSR row 147277, above 1043221. -/
theorem row_147277 : ordinaryPi (FullData.A.row (147277 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1043221) := ⟨Elkies28.K28Z034.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147277 : Fin 149155) 1043221
    Elkies28.K28Z034.datum148.translatedRoot Elkies28.K28Z034.datum149.translatedRoot Elkies28.K28Z034.datum150.translatedRoot
    Elkies28.K28Z034.datum148.exponent Elkies28.K28Z034.datum149.exponent Elkies28.K28Z034.datum150.exponent
    Elkies28.K28Z034.datum148.root Elkies28.K28Z034.datum149.root Elkies28.K28Z034.datum150.root
    81565 81566 81567
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum148 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum148 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum148 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum149 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum149 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum149 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum150 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum150 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum150 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81567, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147277) =
      [(81565, 2), (81566, 2), (81567, 2)])

/-- Fully split scalar CSR row 147278, above 1043311. -/
theorem row_147278 : ordinaryPi (FullData.A.row (147278 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1043311) := ⟨Elkies28.K28Z034.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147278 : Fin 149155) 1043311
    Elkies28.K28Z034.datum155.translatedRoot Elkies28.K28Z034.datum156.translatedRoot Elkies28.K28Z034.datum157.translatedRoot
    Elkies28.K28Z034.datum155.exponent Elkies28.K28Z034.datum156.exponent Elkies28.K28Z034.datum157.exponent
    Elkies28.K28Z034.datum155.root Elkies28.K28Z034.datum156.root Elkies28.K28Z034.datum157.root
    81572 81573 81574
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum155 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum155 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum155 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum156 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum156 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum156 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum157 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum157 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum157 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81574, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147278) =
      [(81572, 2), (81573, 2), (81574, 2)])

/-- Fully split scalar CSR row 147279, above 1043323. -/
theorem row_147279 : ordinaryPi (FullData.A.row (147279 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1043323) := ⟨Elkies28.K28Z034.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147279 : Fin 149155) 1043323
    Elkies28.K28Z034.datum158.translatedRoot Elkies28.K28Z034.datum159.translatedRoot Elkies28.K28Z034.datum160.translatedRoot
    Elkies28.K28Z034.datum158.exponent Elkies28.K28Z034.datum159.exponent Elkies28.K28Z034.datum160.exponent
    Elkies28.K28Z034.datum158.root Elkies28.K28Z034.datum159.root Elkies28.K28Z034.datum160.root
    81575 81576 81577
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum158 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum158 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum158 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum159 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum159 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum159 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum160 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum160 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum160 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81577, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147279) =
      [(81575, 2), (81576, 2), (81577, 2)])

/-- Fully split scalar CSR row 147280, above 1043467. -/
theorem row_147280 : ordinaryPi (FullData.A.row (147280 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1043467) := ⟨Elkies28.K28Z034.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147280 : Fin 149155) 1043467
    Elkies28.K28Z034.datum165.translatedRoot Elkies28.K28Z034.datum166.translatedRoot Elkies28.K28Z034.datum167.translatedRoot
    Elkies28.K28Z034.datum165.exponent Elkies28.K28Z034.datum166.exponent Elkies28.K28Z034.datum167.exponent
    Elkies28.K28Z034.datum165.root Elkies28.K28Z034.datum166.root Elkies28.K28Z034.datum167.root
    81582 81583 81584
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum165 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum165 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum165 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum166 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum166 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum166 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum167 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum167 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum167 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81584, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147280) =
      [(81582, 2), (81583, 2), (81584, 2)])

/-- Fully split scalar CSR row 147281, above 1043587. -/
theorem row_147281 : ordinaryPi (FullData.A.row (147281 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1043587) := ⟨Elkies28.K28Z034.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147281 : Fin 149155) 1043587
    Elkies28.K28Z034.datum171.translatedRoot Elkies28.K28Z034.datum172.translatedRoot Elkies28.K28Z034.datum173.translatedRoot
    Elkies28.K28Z034.datum171.exponent Elkies28.K28Z034.datum172.exponent Elkies28.K28Z034.datum173.exponent
    Elkies28.K28Z034.datum171.root Elkies28.K28Z034.datum172.root Elkies28.K28Z034.datum173.root
    81588 81589 81590
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum171 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum171 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum171 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81588, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum172 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum172 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum172 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum173 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum173 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum173 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81590, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147281) =
      [(81588, 2), (81589, 2), (81590, 2)])

/-- Fully split scalar CSR row 147282, above 1043701. -/
theorem row_147282 : ordinaryPi (FullData.A.row (147282 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1043701) := ⟨Elkies28.K28Z034.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147282 : Fin 149155) 1043701
    Elkies28.K28Z034.datum181.translatedRoot Elkies28.K28Z034.datum182.translatedRoot Elkies28.K28Z034.datum183.translatedRoot
    Elkies28.K28Z034.datum181.exponent Elkies28.K28Z034.datum182.exponent Elkies28.K28Z034.datum183.exponent
    Elkies28.K28Z034.datum181.root Elkies28.K28Z034.datum182.root Elkies28.K28Z034.datum183.root
    81598 81599 81600
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum181 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum181 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum181 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum182 ∈ Elkies28.K28C407.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum182 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum182 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum183 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum183 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum183 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81600, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147282) =
      [(81598, 2), (81599, 2), (81600, 2)])

/-- Fully split scalar CSR row 147283, above 1043723. -/
theorem row_147283 : ordinaryPi (FullData.A.row (147283 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1043723) := ⟨Elkies28.K28Z034.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147283 : Fin 149155) 1043723
    Elkies28.K28Z034.datum184.translatedRoot Elkies28.K28Z034.datum185.translatedRoot Elkies28.K28Z034.datum186.translatedRoot
    Elkies28.K28Z034.datum184.exponent Elkies28.K28Z034.datum185.exponent Elkies28.K28Z034.datum186.exponent
    Elkies28.K28Z034.datum184.root Elkies28.K28Z034.datum185.root Elkies28.K28Z034.datum186.root
    81601 81602 81603
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum184 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum184 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum184 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum185 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum185 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum185 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum186 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum186 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum186 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81603, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147283) =
      [(81601, 2), (81602, 2), (81603, 2)])

/-- Fully split scalar CSR row 147284, above 1043839. -/
theorem row_147284 : ordinaryPi (FullData.A.row (147284 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1043839) := ⟨Elkies28.K28Z034.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147284 : Fin 149155) 1043839
    Elkies28.K28Z034.datum193.translatedRoot Elkies28.K28Z034.datum194.translatedRoot Elkies28.K28Z034.datum195.translatedRoot
    Elkies28.K28Z034.datum193.exponent Elkies28.K28Z034.datum194.exponent Elkies28.K28Z034.datum195.exponent
    Elkies28.K28Z034.datum193.root Elkies28.K28Z034.datum194.root Elkies28.K28Z034.datum195.root
    81610 81611 81612
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum193 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum193 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum193 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81610, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum194 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum194 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum194 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81611, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum195 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum195 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum195 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81612, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147284) =
      [(81610, 2), (81611, 2), (81612, 2)])

/-- Fully split scalar CSR row 147285, above 1043849. -/
theorem row_147285 : ordinaryPi (FullData.A.row (147285 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1043849) := ⟨Elkies28.K28Z034.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147285 : Fin 149155) 1043849
    Elkies28.K28Z034.datum197.translatedRoot Elkies28.K28Z034.datum198.translatedRoot Elkies28.K28Z034.datum199.translatedRoot
    Elkies28.K28Z034.datum197.exponent Elkies28.K28Z034.datum198.exponent Elkies28.K28Z034.datum199.exponent
    Elkies28.K28Z034.datum197.root Elkies28.K28Z034.datum198.root Elkies28.K28Z034.datum199.root
    81614 81615 81616
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum197 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum197 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum197 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum198 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum198 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum198 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum199 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum199 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum199 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81616, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147285) =
      [(81614, 2), (81615, 2), (81616, 2)])

/-- Fully split scalar CSR row 147286, above 1043899. -/
theorem row_147286 : ordinaryPi (FullData.A.row (147286 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1043899) := ⟨Elkies28.K28Z034.datum202.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147286 : Fin 149155) 1043899
    Elkies28.K28Z034.datum202.translatedRoot Elkies28.K28Z034.datum203.translatedRoot Elkies28.K28Z034.datum204.translatedRoot
    Elkies28.K28Z034.datum202.exponent Elkies28.K28Z034.datum203.exponent Elkies28.K28Z034.datum204.exponent
    Elkies28.K28Z034.datum202.root Elkies28.K28Z034.datum203.root Elkies28.K28Z034.datum204.root
    81619 81620 81621
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum202 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum202 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum202 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum203 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum203 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum203 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum204 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum204 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum204 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81621, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147286) =
      [(81619, 2), (81620, 2), (81621, 2)])

/-- Fully split scalar CSR row 147287, above 1044041. -/
theorem row_147287 : ordinaryPi (FullData.A.row (147287 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1044041) := ⟨Elkies28.K28Z034.datum208.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147287 : Fin 149155) 1044041
    Elkies28.K28Z034.datum208.translatedRoot Elkies28.K28Z034.datum209.translatedRoot Elkies28.K28Z034.datum210.translatedRoot
    Elkies28.K28Z034.datum208.exponent Elkies28.K28Z034.datum209.exponent Elkies28.K28Z034.datum210.exponent
    Elkies28.K28Z034.datum208.root Elkies28.K28Z034.datum209.root Elkies28.K28Z034.datum210.root
    81625 81626 81627
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum208 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum208 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum208 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum209 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum209 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum209 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81626, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum210 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum210 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum210 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81627, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147287) =
      [(81625, 2), (81626, 2), (81627, 2)])

/-- Fully split scalar CSR row 147288, above 1044079. -/
theorem row_147288 : ordinaryPi (FullData.A.row (147288 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1044079) := ⟨Elkies28.K28Z034.datum212.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147288 : Fin 149155) 1044079
    Elkies28.K28Z034.datum212.translatedRoot Elkies28.K28Z034.datum213.translatedRoot Elkies28.K28Z034.datum214.translatedRoot
    Elkies28.K28Z034.datum212.exponent Elkies28.K28Z034.datum213.exponent Elkies28.K28Z034.datum214.exponent
    Elkies28.K28Z034.datum212.root Elkies28.K28Z034.datum213.root Elkies28.K28Z034.datum214.root
    81629 81630 81631
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum212 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum212 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum212 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum213 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum213 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum213 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum214 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum214 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum214 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81631, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147288) =
      [(81629, 2), (81630, 2), (81631, 2)])

/-- Fully split scalar CSR row 147289, above 1044149. -/
theorem row_147289 : ordinaryPi (FullData.A.row (147289 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1044149) := ⟨Elkies28.K28Z034.datum216.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147289 : Fin 149155) 1044149
    Elkies28.K28Z034.datum216.translatedRoot Elkies28.K28Z034.datum217.translatedRoot Elkies28.K28Z034.datum218.translatedRoot
    Elkies28.K28Z034.datum216.exponent Elkies28.K28Z034.datum217.exponent Elkies28.K28Z034.datum218.exponent
    Elkies28.K28Z034.datum216.root Elkies28.K28Z034.datum217.root Elkies28.K28Z034.datum218.root
    81633 81634 81635
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum216 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum216 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum216 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum217 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum217 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum217 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum218 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum218 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum218 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81635, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147289) =
      [(81633, 2), (81634, 2), (81635, 2)])

/-- Fully split scalar CSR row 147290, above 1044209. -/
theorem row_147290 : ordinaryPi (FullData.A.row (147290 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1044209) := ⟨Elkies28.K28Z034.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147290 : Fin 149155) 1044209
    Elkies28.K28Z034.datum224.translatedRoot Elkies28.K28Z034.datum225.translatedRoot Elkies28.K28Z034.datum226.translatedRoot
    Elkies28.K28Z034.datum224.exponent Elkies28.K28Z034.datum225.exponent Elkies28.K28Z034.datum226.exponent
    Elkies28.K28Z034.datum224.root Elkies28.K28Z034.datum225.root Elkies28.K28Z034.datum226.root
    81641 81642 81643
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum224 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum224 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum224 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum225 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum225 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum225 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum226 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum226 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum226 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81643, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147290) =
      [(81641, 2), (81642, 2), (81643, 2)])

/-- Fully split scalar CSR row 147291, above 1044247. -/
theorem row_147291 : ordinaryPi (FullData.A.row (147291 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1044247) := ⟨Elkies28.K28Z034.datum229.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147291 : Fin 149155) 1044247
    Elkies28.K28Z034.datum229.translatedRoot Elkies28.K28Z034.datum230.translatedRoot Elkies28.K28Z034.datum231.translatedRoot
    Elkies28.K28Z034.datum229.exponent Elkies28.K28Z034.datum230.exponent Elkies28.K28Z034.datum231.exponent
    Elkies28.K28Z034.datum229.root Elkies28.K28Z034.datum230.root Elkies28.K28Z034.datum231.root
    81646 81647 81648
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum229 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum229 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum229 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum230 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum230 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum230 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum231 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum231 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum231 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81648, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147291) =
      [(81646, 2), (81647, 2), (81648, 2)])

/-- Fully split scalar CSR row 147292, above 1044257. -/
theorem row_147292 : ordinaryPi (FullData.A.row (147292 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1044257) := ⟨Elkies28.K28Z034.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147292 : Fin 149155) 1044257
    Elkies28.K28Z034.datum232.translatedRoot Elkies28.K28Z034.datum233.translatedRoot Elkies28.K28Z034.datum234.translatedRoot
    Elkies28.K28Z034.datum232.exponent Elkies28.K28Z034.datum233.exponent Elkies28.K28Z034.datum234.exponent
    Elkies28.K28Z034.datum232.root Elkies28.K28Z034.datum233.root Elkies28.K28Z034.datum234.root
    81649 81650 81651
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum232 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum232 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum232 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum233 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum233 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum233 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum234 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum234 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum234 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81651, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147292) =
      [(81649, 2), (81650, 2), (81651, 2)])

/-- Fully split scalar CSR row 147293, above 1044343. -/
theorem row_147293 : ordinaryPi (FullData.A.row (147293 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1044343) := ⟨Elkies28.K28Z034.datum239.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147293 : Fin 149155) 1044343
    Elkies28.K28Z034.datum239.translatedRoot Elkies28.K28Z034.datum240.translatedRoot Elkies28.K28Z034.datum241.translatedRoot
    Elkies28.K28Z034.datum239.exponent Elkies28.K28Z034.datum240.exponent Elkies28.K28Z034.datum241.exponent
    Elkies28.K28Z034.datum239.root Elkies28.K28Z034.datum240.root Elkies28.K28Z034.datum241.root
    81656 81657 81658
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum239 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum239 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum239 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81656, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum240 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum240 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum240 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81657, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum241 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum241 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum241 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81658, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147293) =
      [(81656, 2), (81657, 2), (81658, 2)])

/-- Fully split scalar CSR row 147294, above 1044457. -/
theorem row_147294 : ordinaryPi (FullData.A.row (147294 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1044457) := ⟨Elkies28.K28Z034.datum248.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147294 : Fin 149155) 1044457
    Elkies28.K28Z034.datum248.translatedRoot Elkies28.K28Z034.datum249.translatedRoot Elkies28.K28Z034.datum250.translatedRoot
    Elkies28.K28Z034.datum248.exponent Elkies28.K28Z034.datum249.exponent Elkies28.K28Z034.datum250.exponent
    Elkies28.K28Z034.datum248.root Elkies28.K28Z034.datum249.root Elkies28.K28Z034.datum250.root
    81665 81666 81667
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum248 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum248 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum248 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum249 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum249 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum249 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum250 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum250 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum250 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81667, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147294) =
      [(81665, 2), (81666, 2), (81667, 2)])

/-- Fully split scalar CSR row 147295, above 1044833. -/
theorem row_147295 : ordinaryPi (FullData.A.row (147295 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1044833) := ⟨Elkies28.K28Z034.datum267.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147295 : Fin 149155) 1044833
    Elkies28.K28Z034.datum267.translatedRoot Elkies28.K28Z034.datum268.translatedRoot Elkies28.K28Z034.datum269.translatedRoot
    Elkies28.K28Z034.datum267.exponent Elkies28.K28Z034.datum268.exponent Elkies28.K28Z034.datum269.exponent
    Elkies28.K28Z034.datum267.root Elkies28.K28Z034.datum268.root Elkies28.K28Z034.datum269.root
    81684 81685 81686
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum267 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum267 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum267 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum268 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum268 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum268 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum269 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum269 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum269 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81686, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147295) =
      [(81684, 2), (81685, 2), (81686, 2)])

/-- Fully split scalar CSR row 147296, above 1044851. -/
theorem row_147296 : ordinaryPi (FullData.A.row (147296 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1044851) := ⟨Elkies28.K28Z034.datum271.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147296 : Fin 149155) 1044851
    Elkies28.K28Z034.datum271.translatedRoot Elkies28.K28Z034.datum272.translatedRoot Elkies28.K28Z034.datum273.translatedRoot
    Elkies28.K28Z034.datum271.exponent Elkies28.K28Z034.datum272.exponent Elkies28.K28Z034.datum273.exponent
    Elkies28.K28Z034.datum271.root Elkies28.K28Z034.datum272.root Elkies28.K28Z034.datum273.root
    81688 81689 81690
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum271 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum271 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum271 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum272 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum272 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum272 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum273 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum273 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum273 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81690, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147296) =
      [(81688, 2), (81689, 2), (81690, 2)])

/-- Fully split scalar CSR row 147297, above 1044877. -/
theorem row_147297 : ordinaryPi (FullData.A.row (147297 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1044877) := ⟨Elkies28.K28Z034.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147297 : Fin 149155) 1044877
    Elkies28.K28Z034.datum274.translatedRoot Elkies28.K28Z034.datum275.translatedRoot Elkies28.K28Z034.datum276.translatedRoot
    Elkies28.K28Z034.datum274.exponent Elkies28.K28Z034.datum275.exponent Elkies28.K28Z034.datum276.exponent
    Elkies28.K28Z034.datum274.root Elkies28.K28Z034.datum275.root Elkies28.K28Z034.datum276.root
    81691 81692 81693
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum274 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum274 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum274 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum275 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum275 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum275 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum276 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum276 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum276 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81693, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147297) =
      [(81691, 2), (81692, 2), (81693, 2)])

/-- Fully split scalar CSR row 147298, above 1044931. -/
theorem row_147298 : ordinaryPi (FullData.A.row (147298 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1044931) := ⟨Elkies28.K28Z034.datum278.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147298 : Fin 149155) 1044931
    Elkies28.K28Z034.datum278.translatedRoot Elkies28.K28Z034.datum279.translatedRoot Elkies28.K28Z034.datum280.translatedRoot
    Elkies28.K28Z034.datum278.exponent Elkies28.K28Z034.datum279.exponent Elkies28.K28Z034.datum280.exponent
    Elkies28.K28Z034.datum278.root Elkies28.K28Z034.datum279.root Elkies28.K28Z034.datum280.root
    81695 81696 81697
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum278 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum278 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum278 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum279 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum279 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum279 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum280 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum280 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum280 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81697, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147298) =
      [(81695, 2), (81696, 2), (81697, 2)])

/-- Fully split scalar CSR row 147299, above 1045027. -/
theorem row_147299 : ordinaryPi (FullData.A.row (147299 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1045027) := ⟨Elkies28.K28Z034.datum285.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147299 : Fin 149155) 1045027
    Elkies28.K28Z034.datum285.translatedRoot Elkies28.K28Z034.datum286.translatedRoot Elkies28.K28Z034.datum287.translatedRoot
    Elkies28.K28Z034.datum285.exponent Elkies28.K28Z034.datum286.exponent Elkies28.K28Z034.datum287.exponent
    Elkies28.K28Z034.datum285.root Elkies28.K28Z034.datum286.root Elkies28.K28Z034.datum287.root
    81702 81703 81704
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum285 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum285 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum285 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81702, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum286 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum286 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum286 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81703, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum287 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum287 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum287 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81704, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147299) =
      [(81702, 2), (81703, 2), (81704, 2)])

/-- Fully split scalar CSR row 147300, above 1045117. -/
theorem row_147300 : ordinaryPi (FullData.A.row (147300 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1045117) := ⟨Elkies28.K28Z034.datum292.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147300 : Fin 149155) 1045117
    Elkies28.K28Z034.datum292.translatedRoot Elkies28.K28Z034.datum293.translatedRoot Elkies28.K28Z034.datum294.translatedRoot
    Elkies28.K28Z034.datum292.exponent Elkies28.K28Z034.datum293.exponent Elkies28.K28Z034.datum294.exponent
    Elkies28.K28Z034.datum292.root Elkies28.K28Z034.datum293.root Elkies28.K28Z034.datum294.root
    81709 81710 81711
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum292 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum292 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum292 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum293 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum293 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum293 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum294 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum294 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum294 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81711, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147300) =
      [(81709, 2), (81710, 2), (81711, 2)])

/-- Fully split scalar CSR row 147301, above 1045151. -/
theorem row_147301 : ordinaryPi (FullData.A.row (147301 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1045151) := ⟨Elkies28.K28Z034.datum295.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147301 : Fin 149155) 1045151
    Elkies28.K28Z034.datum295.translatedRoot Elkies28.K28Z034.datum296.translatedRoot Elkies28.K28Z034.datum297.translatedRoot
    Elkies28.K28Z034.datum295.exponent Elkies28.K28Z034.datum296.exponent Elkies28.K28Z034.datum297.exponent
    Elkies28.K28Z034.datum295.root Elkies28.K28Z034.datum296.root Elkies28.K28Z034.datum297.root
    81712 81713 81714
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum295 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum295 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum295 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum296 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum296 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum296 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81713, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum297 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum297 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum297 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81714, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147301) =
      [(81712, 2), (81713, 2), (81714, 2)])

/-- Fully split scalar CSR row 147302, above 1045157. -/
theorem row_147302 : ordinaryPi (FullData.A.row (147302 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1045157) := ⟨Elkies28.K28Z034.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147302 : Fin 149155) 1045157
    Elkies28.K28Z034.datum298.translatedRoot Elkies28.K28Z034.datum299.translatedRoot Elkies28.K28Z034.datum300.translatedRoot
    Elkies28.K28Z034.datum298.exponent Elkies28.K28Z034.datum299.exponent Elkies28.K28Z034.datum300.exponent
    Elkies28.K28Z034.datum298.root Elkies28.K28Z034.datum299.root Elkies28.K28Z034.datum300.root
    81715 81716 81717
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum298 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum298 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum298 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum299 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum299 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum299 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum300 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum300 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum300 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81717, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147302) =
      [(81715, 2), (81716, 2), (81717, 2)])

/-- Fully split scalar CSR row 147303, above 1045193. -/
theorem row_147303 : ordinaryPi (FullData.A.row (147303 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1045193) := ⟨Elkies28.K28Z034.datum302.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147303 : Fin 149155) 1045193
    Elkies28.K28Z034.datum302.translatedRoot Elkies28.K28Z034.datum303.translatedRoot Elkies28.K28Z034.datum304.translatedRoot
    Elkies28.K28Z034.datum302.exponent Elkies28.K28Z034.datum303.exponent Elkies28.K28Z034.datum304.exponent
    Elkies28.K28Z034.datum302.root Elkies28.K28Z034.datum303.root Elkies28.K28Z034.datum304.root
    81719 81720 81721
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum302 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum302 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum302 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum303 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum303 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum303 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum304 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum304 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum304 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81721, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147303) =
      [(81719, 2), (81720, 2), (81721, 2)])

/-- Fully split scalar CSR row 147304, above 1045241. -/
theorem row_147304 : ordinaryPi (FullData.A.row (147304 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1045241) := ⟨Elkies28.K28Z034.datum306.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147304 : Fin 149155) 1045241
    Elkies28.K28Z034.datum306.translatedRoot Elkies28.K28Z034.datum307.translatedRoot Elkies28.K28Z034.datum308.translatedRoot
    Elkies28.K28Z034.datum306.exponent Elkies28.K28Z034.datum307.exponent Elkies28.K28Z034.datum308.exponent
    Elkies28.K28Z034.datum306.root Elkies28.K28Z034.datum307.root Elkies28.K28Z034.datum308.root
    81723 81724 81725
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum306 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum306 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum306 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum307 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum307 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum307 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum308 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum308 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum308 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81725, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147304) =
      [(81723, 2), (81724, 2), (81725, 2)])

/-- Fully split scalar CSR row 147305, above 1045409. -/
theorem row_147305 : ordinaryPi (FullData.A.row (147305 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1045409) := ⟨Elkies28.K28Z034.datum313.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147305 : Fin 149155) 1045409
    Elkies28.K28Z034.datum313.translatedRoot Elkies28.K28Z034.datum314.translatedRoot Elkies28.K28Z034.datum315.translatedRoot
    Elkies28.K28Z034.datum313.exponent Elkies28.K28Z034.datum314.exponent Elkies28.K28Z034.datum315.exponent
    Elkies28.K28Z034.datum313.root Elkies28.K28Z034.datum314.root Elkies28.K28Z034.datum315.root
    81730 81731 81732
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum313 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum313 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum313 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum314 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum314 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum314 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum315 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum315 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum315 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81732, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147305) =
      [(81730, 2), (81731, 2), (81732, 2)])

/-- Fully split scalar CSR row 147306, above 1045507. -/
theorem row_147306 : ordinaryPi (FullData.A.row (147306 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1045507) := ⟨Elkies28.K28Z034.datum320.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147306 : Fin 149155) 1045507
    Elkies28.K28Z034.datum320.translatedRoot Elkies28.K28Z034.datum321.translatedRoot Elkies28.K28Z034.datum322.translatedRoot
    Elkies28.K28Z034.datum320.exponent Elkies28.K28Z034.datum321.exponent Elkies28.K28Z034.datum322.exponent
    Elkies28.K28Z034.datum320.root Elkies28.K28Z034.datum321.root Elkies28.K28Z034.datum322.root
    81737 81738 81739
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum320 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum320 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum320 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum321 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum321 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum321 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum322 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum322 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum322 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81739, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147306) =
      [(81737, 2), (81738, 2), (81739, 2)])

/-- Fully split scalar CSR row 147307, above 1045573. -/
theorem row_147307 : ordinaryPi (FullData.A.row (147307 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1045573) := ⟨Elkies28.K28Z034.datum326.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147307 : Fin 149155) 1045573
    Elkies28.K28Z034.datum326.translatedRoot Elkies28.K28Z034.datum327.translatedRoot Elkies28.K28Z034.datum328.translatedRoot
    Elkies28.K28Z034.datum326.exponent Elkies28.K28Z034.datum327.exponent Elkies28.K28Z034.datum328.exponent
    Elkies28.K28Z034.datum326.root Elkies28.K28Z034.datum327.root Elkies28.K28Z034.datum328.root
    81743 81744 81745
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum326 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum326 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum326 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum327 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum327 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum327 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum328 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum328 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum328 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81745, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147307) =
      [(81743, 2), (81744, 2), (81745, 2)])

/-- Fully split scalar CSR row 147308, above 1045607. -/
theorem row_147308 : ordinaryPi (FullData.A.row (147308 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1045607) := ⟨Elkies28.K28Z034.datum329.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147308 : Fin 149155) 1045607
    Elkies28.K28Z034.datum329.translatedRoot Elkies28.K28Z034.datum330.translatedRoot Elkies28.K28Z034.datum331.translatedRoot
    Elkies28.K28Z034.datum329.exponent Elkies28.K28Z034.datum330.exponent Elkies28.K28Z034.datum331.exponent
    Elkies28.K28Z034.datum329.root Elkies28.K28Z034.datum330.root Elkies28.K28Z034.datum331.root
    81746 81747 81748
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum329 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum329 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum329 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum330 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum330 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum330 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum331 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum331 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum331 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81748, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147308) =
      [(81746, 2), (81747, 2), (81748, 2)])

/-- Fully split scalar CSR row 147309, above 1045801. -/
theorem row_147309 : ordinaryPi (FullData.A.row (147309 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1045801) := ⟨Elkies28.K28Z034.datum342.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147309 : Fin 149155) 1045801
    Elkies28.K28Z034.datum342.translatedRoot Elkies28.K28Z034.datum343.translatedRoot Elkies28.K28Z034.datum344.translatedRoot
    Elkies28.K28Z034.datum342.exponent Elkies28.K28Z034.datum343.exponent Elkies28.K28Z034.datum344.exponent
    Elkies28.K28Z034.datum342.root Elkies28.K28Z034.datum343.root Elkies28.K28Z034.datum344.root
    81759 81760 81761
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum342 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum342 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum342 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81759, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum343 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum343 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum343 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum344 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum344 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum344 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81761, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147309) =
      [(81759, 2), (81760, 2), (81761, 2)])

/-- Fully split scalar CSR row 147310, above 1045829. -/
theorem row_147310 : ordinaryPi (FullData.A.row (147310 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1045829) := ⟨Elkies28.K28Z034.datum346.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147310 : Fin 149155) 1045829
    Elkies28.K28Z034.datum346.translatedRoot Elkies28.K28Z034.datum347.translatedRoot Elkies28.K28Z034.datum348.translatedRoot
    Elkies28.K28Z034.datum346.exponent Elkies28.K28Z034.datum347.exponent Elkies28.K28Z034.datum348.exponent
    Elkies28.K28Z034.datum346.root Elkies28.K28Z034.datum347.root Elkies28.K28Z034.datum348.root
    81763 81764 81765
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum346 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum346 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum346 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum347 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum347 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum347 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum348 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum348 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum348 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81765, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147310) =
      [(81763, 2), (81764, 2), (81765, 2)])

/-- Fully split scalar CSR row 147311, above 1046203. -/
theorem row_147311 : ordinaryPi (FullData.A.row (147311 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1046203) := ⟨Elkies28.K28Z034.datum366.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147311 : Fin 149155) 1046203
    Elkies28.K28Z034.datum366.translatedRoot Elkies28.K28Z034.datum367.translatedRoot Elkies28.K28Z034.datum368.translatedRoot
    Elkies28.K28Z034.datum366.exponent Elkies28.K28Z034.datum367.exponent Elkies28.K28Z034.datum368.exponent
    Elkies28.K28Z034.datum366.root Elkies28.K28Z034.datum367.root Elkies28.K28Z034.datum368.root
    81783 81784 81785
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum366 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum366 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum366 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81783, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum367 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum367 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum367 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81784, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum368 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum368 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum368 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81785, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147311) =
      [(81783, 2), (81784, 2), (81785, 2)])

/-- Fully split scalar CSR row 147312, above 1046519. -/
theorem row_147312 : ordinaryPi (FullData.A.row (147312 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1046519) := ⟨Elkies28.K28Z034.datum377.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147312 : Fin 149155) 1046519
    Elkies28.K28Z034.datum377.translatedRoot Elkies28.K28Z034.datum378.translatedRoot Elkies28.K28Z034.datum379.translatedRoot
    Elkies28.K28Z034.datum377.exponent Elkies28.K28Z034.datum378.exponent Elkies28.K28Z034.datum379.exponent
    Elkies28.K28Z034.datum377.root Elkies28.K28Z034.datum378.root Elkies28.K28Z034.datum379.root
    81794 81795 81796
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum377 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum377 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum377 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum378 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum378 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum378 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81795, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum379 ∈ Elkies28.K28C408.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum379 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum379 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81796, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147312) =
      [(81794, 2), (81795, 2), (81796, 2)])

/-- Fully split scalar CSR row 147313, above 1046677. -/
theorem row_147313 : ordinaryPi (FullData.A.row (147313 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1046677) := ⟨Elkies28.K28Z034.datum386.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147313 : Fin 149155) 1046677
    Elkies28.K28Z034.datum386.translatedRoot Elkies28.K28Z034.datum387.translatedRoot Elkies28.K28Z034.datum388.translatedRoot
    Elkies28.K28Z034.datum386.exponent Elkies28.K28Z034.datum387.exponent Elkies28.K28Z034.datum388.exponent
    Elkies28.K28Z034.datum386.root Elkies28.K28Z034.datum387.root Elkies28.K28Z034.datum388.root
    81803 81804 81805
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum386 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum386 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum386 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum387 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum387 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum387 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum388 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum388 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum388 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81805, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147313) =
      [(81803, 2), (81804, 2), (81805, 2)])

/-- Fully split scalar CSR row 147314, above 1046701. -/
theorem row_147314 : ordinaryPi (FullData.A.row (147314 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1046701) := ⟨Elkies28.K28Z034.datum390.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147314 : Fin 149155) 1046701
    Elkies28.K28Z034.datum390.translatedRoot Elkies28.K28Z034.datum391.translatedRoot Elkies28.K28Z034.datum392.translatedRoot
    Elkies28.K28Z034.datum390.exponent Elkies28.K28Z034.datum391.exponent Elkies28.K28Z034.datum392.exponent
    Elkies28.K28Z034.datum390.root Elkies28.K28Z034.datum391.root Elkies28.K28Z034.datum392.root
    81807 81808 81809
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum390 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum390 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum390 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum391 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum391 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum391 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum392 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum392 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum392 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81809, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147314) =
      [(81807, 2), (81808, 2), (81809, 2)])

/-- Fully split scalar CSR row 147315, above 1046711. -/
theorem row_147315 : ordinaryPi (FullData.A.row (147315 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1046711) := ⟨Elkies28.K28Z034.datum393.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147315 : Fin 149155) 1046711
    Elkies28.K28Z034.datum393.translatedRoot Elkies28.K28Z034.datum394.translatedRoot Elkies28.K28Z034.datum395.translatedRoot
    Elkies28.K28Z034.datum393.exponent Elkies28.K28Z034.datum394.exponent Elkies28.K28Z034.datum395.exponent
    Elkies28.K28Z034.datum393.root Elkies28.K28Z034.datum394.root Elkies28.K28Z034.datum395.root
    81810 81811 81812
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum393 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum393 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum393 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum394 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum394 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum394 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum395 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum395 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum395 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81812, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147315) =
      [(81810, 2), (81811, 2), (81812, 2)])

/-- Fully split scalar CSR row 147316, above 1046807. -/
theorem row_147316 : ordinaryPi (FullData.A.row (147316 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1046807) := ⟨Elkies28.K28Z034.datum398.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147316 : Fin 149155) 1046807
    Elkies28.K28Z034.datum398.translatedRoot Elkies28.K28Z034.datum399.translatedRoot Elkies28.K28Z034.datum400.translatedRoot
    Elkies28.K28Z034.datum398.exponent Elkies28.K28Z034.datum399.exponent Elkies28.K28Z034.datum400.exponent
    Elkies28.K28Z034.datum398.root Elkies28.K28Z034.datum399.root Elkies28.K28Z034.datum400.root
    81815 81816 81817
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum398 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum398 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum398 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81815, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum399 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum399 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum399 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum400 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum400 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum400 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum400 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum400 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81817, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147316) =
      [(81815, 2), (81816, 2), (81817, 2)])

/-- Fully split scalar CSR row 147317, above 1046951. -/
theorem row_147317 : ordinaryPi (FullData.A.row (147317 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1046951) := ⟨Elkies28.K28Z034.datum406.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147317 : Fin 149155) 1046951
    Elkies28.K28Z034.datum406.translatedRoot Elkies28.K28Z034.datum407.translatedRoot Elkies28.K28Z034.datum408.translatedRoot
    Elkies28.K28Z034.datum406.exponent Elkies28.K28Z034.datum407.exponent Elkies28.K28Z034.datum408.exponent
    Elkies28.K28Z034.datum406.root Elkies28.K28Z034.datum407.root Elkies28.K28Z034.datum408.root
    81823 81824 81825
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum406 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum406 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum406 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum406 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum406 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum407 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum407 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum407 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum407 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum407 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum408 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum408 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum408 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum408 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum408 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81825, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147317) =
      [(81823, 2), (81824, 2), (81825, 2)])

/-- Fully split scalar CSR row 147318, above 1047107. -/
theorem row_147318 : ordinaryPi (FullData.A.row (147318 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1047107) := ⟨Elkies28.K28Z034.datum416.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147318 : Fin 149155) 1047107
    Elkies28.K28Z034.datum416.translatedRoot Elkies28.K28Z034.datum417.translatedRoot Elkies28.K28Z034.datum418.translatedRoot
    Elkies28.K28Z034.datum416.exponent Elkies28.K28Z034.datum417.exponent Elkies28.K28Z034.datum418.exponent
    Elkies28.K28Z034.datum416.root Elkies28.K28Z034.datum417.root Elkies28.K28Z034.datum418.root
    81833 81834 81835
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum416 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum416 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum416 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum417 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum417 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum417 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum418 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum418 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum418 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81835, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147318) =
      [(81833, 2), (81834, 2), (81835, 2)])

/-- Fully split scalar CSR row 147319, above 1047127. -/
theorem row_147319 : ordinaryPi (FullData.A.row (147319 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1047127) := ⟨Elkies28.K28Z034.datum419.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147319 : Fin 149155) 1047127
    Elkies28.K28Z034.datum419.translatedRoot Elkies28.K28Z034.datum420.translatedRoot Elkies28.K28Z034.datum421.translatedRoot
    Elkies28.K28Z034.datum419.exponent Elkies28.K28Z034.datum420.exponent Elkies28.K28Z034.datum421.exponent
    Elkies28.K28Z034.datum419.root Elkies28.K28Z034.datum420.root Elkies28.K28Z034.datum421.root
    81836 81837 81838
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum419 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum419 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum419 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum419 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum419 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum420 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum420 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum420 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum420 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum420 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum421 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum421 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum421 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum421 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum421 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81838, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147319) =
      [(81836, 2), (81837, 2), (81838, 2)])

/-- Fully split scalar CSR row 147320, above 1047139. -/
theorem row_147320 : ordinaryPi (FullData.A.row (147320 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1047139) := ⟨Elkies28.K28Z034.datum423.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147320 : Fin 149155) 1047139
    Elkies28.K28Z034.datum423.translatedRoot Elkies28.K28Z034.datum424.translatedRoot Elkies28.K28Z034.datum425.translatedRoot
    Elkies28.K28Z034.datum423.exponent Elkies28.K28Z034.datum424.exponent Elkies28.K28Z034.datum425.exponent
    Elkies28.K28Z034.datum423.root Elkies28.K28Z034.datum424.root Elkies28.K28Z034.datum425.root
    81840 81841 81842
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum423 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum423 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum423 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum424 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum424 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum424 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum424 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum424 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum425 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum425 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum425 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum425 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum425 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81842, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147320) =
      [(81840, 2), (81841, 2), (81842, 2)])

/-- Fully split scalar CSR row 147321, above 1047199. -/
theorem row_147321 : ordinaryPi (FullData.A.row (147321 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1047199) := ⟨Elkies28.K28Z034.datum429.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147321 : Fin 149155) 1047199
    Elkies28.K28Z034.datum429.translatedRoot Elkies28.K28Z034.datum430.translatedRoot Elkies28.K28Z034.datum431.translatedRoot
    Elkies28.K28Z034.datum429.exponent Elkies28.K28Z034.datum430.exponent Elkies28.K28Z034.datum431.exponent
    Elkies28.K28Z034.datum429.root Elkies28.K28Z034.datum430.root Elkies28.K28Z034.datum431.root
    81846 81847 81848
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum429 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum429 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum429 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum429 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum429 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum430 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum430 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum430 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum430 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum430 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81847, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum431 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum431 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum431 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum431 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum431 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81848, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147321) =
      [(81846, 2), (81847, 2), (81848, 2)])

/-- Fully split scalar CSR row 147322, above 1047373. -/
theorem row_147322 : ordinaryPi (FullData.A.row (147322 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1047373) := ⟨Elkies28.K28Z034.datum439.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147322 : Fin 149155) 1047373
    Elkies28.K28Z034.datum439.translatedRoot Elkies28.K28Z034.datum440.translatedRoot Elkies28.K28Z034.datum441.translatedRoot
    Elkies28.K28Z034.datum439.exponent Elkies28.K28Z034.datum440.exponent Elkies28.K28Z034.datum441.exponent
    Elkies28.K28Z034.datum439.root Elkies28.K28Z034.datum440.root Elkies28.K28Z034.datum441.root
    81856 81857 81858
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum439 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum439 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum439 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum439 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum439 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81856, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum440 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum440 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum440 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum440 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum440 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum441 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum441 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum441 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81858, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147322) =
      [(81856, 2), (81857, 2), (81858, 2)])

/-- Fully split scalar CSR row 147323, above 1047479. -/
theorem row_147323 : ordinaryPi (FullData.A.row (147323 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1047479) := ⟨Elkies28.K28Z034.datum444.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147323 : Fin 149155) 1047479
    Elkies28.K28Z034.datum444.translatedRoot Elkies28.K28Z034.datum445.translatedRoot Elkies28.K28Z034.datum446.translatedRoot
    Elkies28.K28Z034.datum444.exponent Elkies28.K28Z034.datum445.exponent Elkies28.K28Z034.datum446.exponent
    Elkies28.K28Z034.datum444.root Elkies28.K28Z034.datum445.root Elkies28.K28Z034.datum446.root
    81861 81862 81863
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum444 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum444 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum444 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum444 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum444 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum445 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum445 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum445 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum446 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum446 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum446 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81863, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147323) =
      [(81861, 2), (81862, 2), (81863, 2)])

/-- Fully split scalar CSR row 147324, above 1047589. -/
theorem row_147324 : ordinaryPi (FullData.A.row (147324 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1047589) := ⟨Elkies28.K28Z034.datum452.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147324 : Fin 149155) 1047589
    Elkies28.K28Z034.datum452.translatedRoot Elkies28.K28Z034.datum453.translatedRoot Elkies28.K28Z034.datum454.translatedRoot
    Elkies28.K28Z034.datum452.exponent Elkies28.K28Z034.datum453.exponent Elkies28.K28Z034.datum454.exponent
    Elkies28.K28Z034.datum452.root Elkies28.K28Z034.datum453.root Elkies28.K28Z034.datum454.root
    81869 81870 81871
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum452 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum452 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum452 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum453 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum453 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum453 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum453 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum453 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81870, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum454 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum454 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum454 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum454 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum454 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81871, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147324) =
      [(81869, 2), (81870, 2), (81871, 2)])

/-- Fully split scalar CSR row 147325, above 1047649. -/
theorem row_147325 : ordinaryPi (FullData.A.row (147325 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1047649) := ⟨Elkies28.K28Z034.datum456.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147325 : Fin 149155) 1047649
    Elkies28.K28Z034.datum456.translatedRoot Elkies28.K28Z034.datum457.translatedRoot Elkies28.K28Z034.datum458.translatedRoot
    Elkies28.K28Z034.datum456.exponent Elkies28.K28Z034.datum457.exponent Elkies28.K28Z034.datum458.exponent
    Elkies28.K28Z034.datum456.root Elkies28.K28Z034.datum457.root Elkies28.K28Z034.datum458.root
    81873 81874 81875
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum456 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum456 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum456 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum456 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum456 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum457 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum457 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum457 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum458 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum458 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum458 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum458 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum458 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81875, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147325) =
      [(81873, 2), (81874, 2), (81875, 2)])

/-- Fully split scalar CSR row 147326, above 1047689. -/
theorem row_147326 : ordinaryPi (FullData.A.row (147326 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1047689) := ⟨Elkies28.K28Z034.datum462.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147326 : Fin 149155) 1047689
    Elkies28.K28Z034.datum462.translatedRoot Elkies28.K28Z034.datum463.translatedRoot Elkies28.K28Z034.datum464.translatedRoot
    Elkies28.K28Z034.datum462.exponent Elkies28.K28Z034.datum463.exponent Elkies28.K28Z034.datum464.exponent
    Elkies28.K28Z034.datum462.root Elkies28.K28Z034.datum463.root Elkies28.K28Z034.datum464.root
    81879 81880 81881
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum462 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum462 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum462 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum462 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum462 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum463 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum463 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum463 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum464 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum464 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum464 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum464 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum464 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81881, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147326) =
      [(81879, 2), (81880, 2), (81881, 2)])

/-- Fully split scalar CSR row 147327, above 1047887. -/
theorem row_147327 : ordinaryPi (FullData.A.row (147327 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1047887) := ⟨Elkies28.K28Z034.datum471.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147327 : Fin 149155) 1047887
    Elkies28.K28Z034.datum471.translatedRoot Elkies28.K28Z034.datum472.translatedRoot Elkies28.K28Z034.datum473.translatedRoot
    Elkies28.K28Z034.datum471.exponent Elkies28.K28Z034.datum472.exponent Elkies28.K28Z034.datum473.exponent
    Elkies28.K28Z034.datum471.root Elkies28.K28Z034.datum472.root Elkies28.K28Z034.datum473.root
    81888 81889 81890
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum471 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum471 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum471 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum471 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum471 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum472 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum472 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum472 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum473 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum473 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum473 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum473 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum473 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81890, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147327) =
      [(81888, 2), (81889, 2), (81890, 2)])

/-- Fully split scalar CSR row 147328, above 1047941. -/
theorem row_147328 : ordinaryPi (FullData.A.row (147328 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1047941) := ⟨Elkies28.K28Z034.datum476.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147328 : Fin 149155) 1047941
    Elkies28.K28Z034.datum476.translatedRoot Elkies28.K28Z034.datum477.translatedRoot Elkies28.K28Z034.datum478.translatedRoot
    Elkies28.K28Z034.datum476.exponent Elkies28.K28Z034.datum477.exponent Elkies28.K28Z034.datum478.exponent
    Elkies28.K28Z034.datum476.root Elkies28.K28Z034.datum477.root Elkies28.K28Z034.datum478.root
    81893 81894 81895
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum476 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum476 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum476 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum476 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum476 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum477 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum477 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum477 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum477 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum477 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum478 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum478 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum478 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81895, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147328) =
      [(81893, 2), (81894, 2), (81895, 2)])

/-- Fully split scalar CSR row 147329, above 1047971. -/
theorem row_147329 : ordinaryPi (FullData.A.row (147329 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1047971) := ⟨Elkies28.K28Z034.datum479.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147329 : Fin 149155) 1047971
    Elkies28.K28Z034.datum479.translatedRoot Elkies28.K28Z034.datum480.translatedRoot Elkies28.K28Z034.datum481.translatedRoot
    Elkies28.K28Z034.datum479.exponent Elkies28.K28Z034.datum480.exponent Elkies28.K28Z034.datum481.exponent
    Elkies28.K28Z034.datum479.root Elkies28.K28Z034.datum480.root Elkies28.K28Z034.datum481.root
    81896 81897 81898
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum479 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum479 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum479 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum480 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum480 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum480 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum481 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum481 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum481 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum481 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum481 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81898, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147329) =
      [(81896, 2), (81897, 2), (81898, 2)])

/-- Fully split scalar CSR row 147330, above 1048009. -/
theorem row_147330 : ordinaryPi (FullData.A.row (147330 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1048009) := ⟨Elkies28.K28Z034.datum486.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147330 : Fin 149155) 1048009
    Elkies28.K28Z034.datum486.translatedRoot Elkies28.K28Z034.datum487.translatedRoot Elkies28.K28Z034.datum488.translatedRoot
    Elkies28.K28Z034.datum486.exponent Elkies28.K28Z034.datum487.exponent Elkies28.K28Z034.datum488.exponent
    Elkies28.K28Z034.datum486.root Elkies28.K28Z034.datum487.root Elkies28.K28Z034.datum488.root
    81903 81904 81905
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum486 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum486 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum486 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum487 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum487 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum487 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum488 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum488 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum488 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81905, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147330) =
      [(81903, 2), (81904, 2), (81905, 2)])

/-- Fully split scalar CSR row 147331, above 1048043. -/
theorem row_147331 : ordinaryPi (FullData.A.row (147331 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1048043) := ⟨Elkies28.K28Z034.datum489.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147331 : Fin 149155) 1048043
    Elkies28.K28Z034.datum489.translatedRoot Elkies28.K28Z034.datum490.translatedRoot Elkies28.K28Z034.datum491.translatedRoot
    Elkies28.K28Z034.datum489.exponent Elkies28.K28Z034.datum490.exponent Elkies28.K28Z034.datum491.exponent
    Elkies28.K28Z034.datum489.root Elkies28.K28Z034.datum490.root Elkies28.K28Z034.datum491.root
    81906 81907 81908
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum489 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum489 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum489 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum489 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum489 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81906, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum490 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum490 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum490 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum490 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum490 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81907, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum491 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum491 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum491 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum491 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum491 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81908, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147331) =
      [(81906, 2), (81907, 2), (81908, 2)])

/-- Fully split scalar CSR row 147332, above 1048051. -/
theorem row_147332 : ordinaryPi (FullData.A.row (147332 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1048051) := ⟨Elkies28.K28Z034.datum492.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147332 : Fin 149155) 1048051
    Elkies28.K28Z034.datum492.translatedRoot Elkies28.K28Z034.datum493.translatedRoot Elkies28.K28Z034.datum494.translatedRoot
    Elkies28.K28Z034.datum492.exponent Elkies28.K28Z034.datum493.exponent Elkies28.K28Z034.datum494.exponent
    Elkies28.K28Z034.datum492.root Elkies28.K28Z034.datum493.root Elkies28.K28Z034.datum494.root
    81909 81910 81911
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum492 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum492 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum492 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum493 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum493 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum493 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum493 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum493 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum494 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum494 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum494 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum494 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum494 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81911, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147332) =
      [(81909, 2), (81910, 2), (81911, 2)])

/-- Fully split scalar CSR row 147333, above 1048063. -/
theorem row_147333 : ordinaryPi (FullData.A.row (147333 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1048063) := ⟨Elkies28.K28Z034.datum495.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147333 : Fin 149155) 1048063
    Elkies28.K28Z034.datum495.translatedRoot Elkies28.K28Z034.datum496.translatedRoot Elkies28.K28Z034.datum497.translatedRoot
    Elkies28.K28Z034.datum495.exponent Elkies28.K28Z034.datum496.exponent Elkies28.K28Z034.datum497.exponent
    Elkies28.K28Z034.datum495.root Elkies28.K28Z034.datum496.root Elkies28.K28Z034.datum497.root
    81912 81913 81914
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum495 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum495 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum495 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum495 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum495 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum496 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum496 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum496 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum496 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum496 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum497 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum497 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum497 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81914, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147333) =
      [(81912, 2), (81913, 2), (81914, 2)])

/-- Fully split scalar CSR row 147334, above 1048127. -/
theorem row_147334 : ordinaryPi (FullData.A.row (147334 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1048127) := ⟨Elkies28.K28Z034.datum498.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147334 : Fin 149155) 1048127
    Elkies28.K28Z034.datum498.translatedRoot Elkies28.K28Z034.datum499.translatedRoot Elkies28.K28Z034.datum500.translatedRoot
    Elkies28.K28Z034.datum498.exponent Elkies28.K28Z034.datum499.exponent Elkies28.K28Z034.datum500.exponent
    Elkies28.K28Z034.datum498.root Elkies28.K28Z034.datum499.root Elkies28.K28Z034.datum500.root
    81915 81916 81917
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum498 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum498 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum498 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum498 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum498 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum499 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum499 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum499 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum499 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum499 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum500 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum500 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum500 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum500 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum500 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81917, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147334) =
      [(81915, 2), (81916, 2), (81917, 2)])

/-- Fully split scalar CSR row 147335, above 1048139. -/
theorem row_147335 : ordinaryPi (FullData.A.row (147335 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1048139) := ⟨Elkies28.K28Z034.datum501.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147335 : Fin 149155) 1048139
    Elkies28.K28Z034.datum501.translatedRoot Elkies28.K28Z034.datum502.translatedRoot Elkies28.K28Z034.datum503.translatedRoot
    Elkies28.K28Z034.datum501.exponent Elkies28.K28Z034.datum502.exponent Elkies28.K28Z034.datum503.exponent
    Elkies28.K28Z034.datum501.root Elkies28.K28Z034.datum502.root Elkies28.K28Z034.datum503.root
    81918 81919 81920
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum501 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum501 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum501 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum502 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum502 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum502 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum502 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum502 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81919, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum503 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum503 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum503 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum503 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum503 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81920, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147335) =
      [(81918, 2), (81919, 2), (81920, 2)])

/-- Fully split scalar CSR row 147336, above 1048193. -/
theorem row_147336 : ordinaryPi (FullData.A.row (147336 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1048193) := ⟨Elkies28.K28Z034.datum505.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147336 : Fin 149155) 1048193
    Elkies28.K28Z034.datum505.translatedRoot Elkies28.K28Z034.datum506.translatedRoot Elkies28.K28Z034.datum507.translatedRoot
    Elkies28.K28Z034.datum505.exponent Elkies28.K28Z034.datum506.exponent Elkies28.K28Z034.datum507.exponent
    Elkies28.K28Z034.datum505.root Elkies28.K28Z034.datum506.root Elkies28.K28Z034.datum507.root
    81922 81923 81924
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum505 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum505 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum505 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum506 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum506 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum506 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum507 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum507 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum507 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81924, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147336) =
      [(81922, 2), (81923, 2), (81924, 2)])

/-- Fully split scalar CSR row 147337, above 1048343. -/
theorem row_147337 : ordinaryPi (FullData.A.row (147337 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1048343) := ⟨Elkies28.K28Z034.datum512.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147337 : Fin 149155) 1048343
    Elkies28.K28Z034.datum512.translatedRoot Elkies28.K28Z034.datum513.translatedRoot Elkies28.K28Z034.datum514.translatedRoot
    Elkies28.K28Z034.datum512.exponent Elkies28.K28Z034.datum513.exponent Elkies28.K28Z034.datum514.exponent
    Elkies28.K28Z034.datum512.root Elkies28.K28Z034.datum513.root Elkies28.K28Z034.datum514.root
    81929 81930 81931
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum512 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum512 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum512 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81929, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum513 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum513 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum513 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum513 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum513 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum514 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum514 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum514 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum514 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum514 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81931, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147337) =
      [(81929, 2), (81930, 2), (81931, 2)])

/-- Fully split scalar CSR row 147338, above 1048361. -/
theorem row_147338 : ordinaryPi (FullData.A.row (147338 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1048361) := ⟨Elkies28.K28Z034.datum516.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147338 : Fin 149155) 1048361
    Elkies28.K28Z034.datum516.translatedRoot Elkies28.K28Z034.datum517.translatedRoot Elkies28.K28Z034.datum518.translatedRoot
    Elkies28.K28Z034.datum516.exponent Elkies28.K28Z034.datum517.exponent Elkies28.K28Z034.datum518.exponent
    Elkies28.K28Z034.datum516.root Elkies28.K28Z034.datum517.root Elkies28.K28Z034.datum518.root
    81933 81934 81935
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum516 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum516 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum516 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum516 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum516 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum517 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum517 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum517 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum518 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum518 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum518 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum518 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum518 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81935, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147338) =
      [(81933, 2), (81934, 2), (81935, 2)])

/-- Fully split scalar CSR row 147339, above 1048391. -/
theorem row_147339 : ordinaryPi (FullData.A.row (147339 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1048391) := ⟨Elkies28.K28Z034.datum520.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147339 : Fin 149155) 1048391
    Elkies28.K28Z034.datum520.translatedRoot Elkies28.K28Z034.datum521.translatedRoot Elkies28.K28Z034.datum522.translatedRoot
    Elkies28.K28Z034.datum520.exponent Elkies28.K28Z034.datum521.exponent Elkies28.K28Z034.datum522.exponent
    Elkies28.K28Z034.datum520.root Elkies28.K28Z034.datum521.root Elkies28.K28Z034.datum522.root
    81937 81938 81939
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum520 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum520 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum520 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum520 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum520 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum521 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum521 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum521 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum521 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum521 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81938, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum522 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum522 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum522 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum522 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum522 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81939, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147339) =
      [(81937, 2), (81938, 2), (81939, 2)])

/-- Fully split scalar CSR row 147340, above 1048601. -/
theorem row_147340 : ordinaryPi (FullData.A.row (147340 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1048601) := ⟨Elkies28.K28Z034.datum527.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147340 : Fin 149155) 1048601
    Elkies28.K28Z034.datum527.translatedRoot Elkies28.K28Z034.datum528.translatedRoot Elkies28.K28Z034.datum529.translatedRoot
    Elkies28.K28Z034.datum527.exponent Elkies28.K28Z034.datum528.exponent Elkies28.K28Z034.datum529.exponent
    Elkies28.K28Z034.datum527.root Elkies28.K28Z034.datum528.root Elkies28.K28Z034.datum529.root
    81944 81945 81946
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum527 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum527 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum527 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum527 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum527 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum528 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum528 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum528 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum528 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum528 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum529 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum529 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum529 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum529 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum529 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81946, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147340) =
      [(81944, 2), (81945, 2), (81946, 2)])

/-- Fully split scalar CSR row 147341, above 1048681. -/
theorem row_147341 : ordinaryPi (FullData.A.row (147341 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1048681) := ⟨Elkies28.K28Z034.datum533.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147341 : Fin 149155) 1048681
    Elkies28.K28Z034.datum533.translatedRoot Elkies28.K28Z034.datum534.translatedRoot Elkies28.K28Z034.datum535.translatedRoot
    Elkies28.K28Z034.datum533.exponent Elkies28.K28Z034.datum534.exponent Elkies28.K28Z034.datum535.exponent
    Elkies28.K28Z034.datum533.root Elkies28.K28Z034.datum534.root Elkies28.K28Z034.datum535.root
    81950 81951 81952
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum533 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum533 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum533 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum533 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum533 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum534 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum534 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum534 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum534 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum534 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum535 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum535 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum535 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum535 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum535 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81952, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147341) =
      [(81950, 2), (81951, 2), (81952, 2)])

/-- Fully split scalar CSR row 147342, above 1048717. -/
theorem row_147342 : ordinaryPi (FullData.A.row (147342 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1048717) := ⟨Elkies28.K28Z034.datum537.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147342 : Fin 149155) 1048717
    Elkies28.K28Z034.datum537.translatedRoot Elkies28.K28Z034.datum538.translatedRoot Elkies28.K28Z034.datum539.translatedRoot
    Elkies28.K28Z034.datum537.exponent Elkies28.K28Z034.datum538.exponent Elkies28.K28Z034.datum539.exponent
    Elkies28.K28Z034.datum537.root Elkies28.K28Z034.datum538.root Elkies28.K28Z034.datum539.root
    81954 81955 81956
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum537 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum537 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum537 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum538 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum538 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum538 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum539 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum539 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum539 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum539 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum539 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81956, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147342) =
      [(81954, 2), (81955, 2), (81956, 2)])

/-- Fully split scalar CSR row 147343, above 1048829. -/
theorem row_147343 : ordinaryPi (FullData.A.row (147343 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1048829) := ⟨Elkies28.K28Z034.datum543.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147343 : Fin 149155) 1048829
    Elkies28.K28Z034.datum543.translatedRoot Elkies28.K28Z034.datum544.translatedRoot Elkies28.K28Z034.datum545.translatedRoot
    Elkies28.K28Z034.datum543.exponent Elkies28.K28Z034.datum544.exponent Elkies28.K28Z034.datum545.exponent
    Elkies28.K28Z034.datum543.root Elkies28.K28Z034.datum544.root Elkies28.K28Z034.datum545.root
    81960 81961 81962
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum543 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum543 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum543 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum543 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum543 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum544 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum544 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum544 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum544 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum544 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum545 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum545 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum545 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum545 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum545 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81962, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147343) =
      [(81960, 2), (81961, 2), (81962, 2)])

/-- Fully split scalar CSR row 147344, above 1048867. -/
theorem row_147344 : ordinaryPi (FullData.A.row (147344 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1048867) := ⟨Elkies28.K28Z034.datum547.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147344 : Fin 149155) 1048867
    Elkies28.K28Z034.datum547.translatedRoot Elkies28.K28Z034.datum548.translatedRoot Elkies28.K28Z034.datum549.translatedRoot
    Elkies28.K28Z034.datum547.exponent Elkies28.K28Z034.datum548.exponent Elkies28.K28Z034.datum549.exponent
    Elkies28.K28Z034.datum547.root Elkies28.K28Z034.datum548.root Elkies28.K28Z034.datum549.root
    81964 81965 81966
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum547 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum547 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum547 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum547 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum547 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum548 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum548 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum548 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum549 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum549 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum549 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum549 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum549 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81966, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147344) =
      [(81964, 2), (81965, 2), (81966, 2)])

/-- Fully split scalar CSR row 147345, above 1048891. -/
theorem row_147345 : ordinaryPi (FullData.A.row (147345 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1048891) := ⟨Elkies28.K28Z034.datum551.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147345 : Fin 149155) 1048891
    Elkies28.K28Z034.datum551.translatedRoot Elkies28.K28Z034.datum552.translatedRoot Elkies28.K28Z034.datum553.translatedRoot
    Elkies28.K28Z034.datum551.exponent Elkies28.K28Z034.datum552.exponent Elkies28.K28Z034.datum553.exponent
    Elkies28.K28Z034.datum551.root Elkies28.K28Z034.datum552.root Elkies28.K28Z034.datum553.root
    81968 81969 81970
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum551 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum551 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum551 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum551 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum551 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum552 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum552 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum552 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum553 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum553 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum553 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum553 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum553 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81970, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147345) =
      [(81968, 2), (81969, 2), (81970, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
