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
/-- Fully split scalar CSR row 137346, above 249943. -/
theorem row_137346 : ordinaryPi (FullData.A.row (137346 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 249943) := ⟨Elkies28.K28Q011.datum250.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137346 : Fin 149155) 249943
    Elkies28.K28Q011.datum250.translatedRoot Elkies28.K28Q011.datum251.translatedRoot Elkies28.K28Q011.datum252.translatedRoot
    Elkies28.K28Q011.datum250.exponent Elkies28.K28Q011.datum251.exponent Elkies28.K28Q011.datum252.exponent
    Elkies28.K28Q011.datum250.root Elkies28.K28Q011.datum251.root Elkies28.K28Q011.datum252.root
    22067 22068 22069
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum250 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum250 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum250 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22067, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum251 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum251 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum251 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum252 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum252 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum252 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22069, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137346) =
      [(22067, 2), (22068, 2), (22069, 2)])

/-- Fully split scalar CSR row 137347, above 250051. -/
theorem row_137347 : ordinaryPi (FullData.A.row (137347 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 250051) := ⟨Elkies28.K28Q011.datum262.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137347 : Fin 149155) 250051
    Elkies28.K28Q011.datum262.translatedRoot Elkies28.K28Q011.datum263.translatedRoot Elkies28.K28Q011.datum264.translatedRoot
    Elkies28.K28Q011.datum262.exponent Elkies28.K28Q011.datum263.exponent Elkies28.K28Q011.datum264.exponent
    Elkies28.K28Q011.datum262.root Elkies28.K28Q011.datum263.root Elkies28.K28Q011.datum264.root
    22079 22080 22081
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum262 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum262 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum262 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum263 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum263 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum263 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum264 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum264 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum264 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22081, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137347) =
      [(22079, 2), (22080, 2), (22081, 2)])

/-- Fully split scalar CSR row 137348, above 250153. -/
theorem row_137348 : ordinaryPi (FullData.A.row (137348 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 250153) := ⟨Elkies28.K28Q011.datum269.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137348 : Fin 149155) 250153
    Elkies28.K28Q011.datum269.translatedRoot Elkies28.K28Q011.datum270.translatedRoot Elkies28.K28Q011.datum271.translatedRoot
    Elkies28.K28Q011.datum269.exponent Elkies28.K28Q011.datum270.exponent Elkies28.K28Q011.datum271.exponent
    Elkies28.K28Q011.datum269.root Elkies28.K28Q011.datum270.root Elkies28.K28Q011.datum271.root
    22086 22087 22088
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum269 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum269 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum269 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum270 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum270 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum270 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum271 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum271 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum271 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22088, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137348) =
      [(22086, 2), (22087, 2), (22088, 2)])

/-- Fully split scalar CSR row 137349, above 250301. -/
theorem row_137349 : ordinaryPi (FullData.A.row (137349 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 250301) := ⟨Elkies28.K28Q011.datum275.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137349 : Fin 149155) 250301
    Elkies28.K28Q011.datum275.translatedRoot Elkies28.K28Q011.datum276.translatedRoot Elkies28.K28Q011.datum277.translatedRoot
    Elkies28.K28Q011.datum275.exponent Elkies28.K28Q011.datum276.exponent Elkies28.K28Q011.datum277.exponent
    Elkies28.K28Q011.datum275.root Elkies28.K28Q011.datum276.root Elkies28.K28Q011.datum277.root
    22092 22093 22094
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum275 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum275 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum275 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum276 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum276 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum276 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum277 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum277 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum277 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22094, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137349) =
      [(22092, 2), (22093, 2), (22094, 2)])

/-- Fully split scalar CSR row 137350, above 250441. -/
theorem row_137350 : ordinaryPi (FullData.A.row (137350 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 250441) := ⟨Elkies28.K28Q011.datum281.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137350 : Fin 149155) 250441
    Elkies28.K28Q011.datum281.translatedRoot Elkies28.K28Q011.datum282.translatedRoot Elkies28.K28Q011.datum283.translatedRoot
    Elkies28.K28Q011.datum281.exponent Elkies28.K28Q011.datum282.exponent Elkies28.K28Q011.datum283.exponent
    Elkies28.K28Q011.datum281.root Elkies28.K28Q011.datum282.root Elkies28.K28Q011.datum283.root
    22098 22099 22100
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum281 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum281 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum281 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum282 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum282 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum282 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum283 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum283 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum283 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22100, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137350) =
      [(22098, 2), (22099, 2), (22100, 2)])

/-- Fully split scalar CSR row 137351, above 250693. -/
theorem row_137351 : ordinaryPi (FullData.A.row (137351 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 250693) := ⟨Elkies28.K28Q011.datum289.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137351 : Fin 149155) 250693
    Elkies28.K28Q011.datum289.translatedRoot Elkies28.K28Q011.datum290.translatedRoot Elkies28.K28Q011.datum291.translatedRoot
    Elkies28.K28Q011.datum289.exponent Elkies28.K28Q011.datum290.exponent Elkies28.K28Q011.datum291.exponent
    Elkies28.K28Q011.datum289.root Elkies28.K28Q011.datum290.root Elkies28.K28Q011.datum291.root
    22106 22107 22108
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum289 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum289 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum289 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum290 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum290 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum290 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum291 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum291 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum291 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22108, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137351) =
      [(22106, 2), (22107, 2), (22108, 2)])

/-- Fully split scalar CSR row 137352, above 250753. -/
theorem row_137352 : ordinaryPi (FullData.A.row (137352 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 250753) := ⟨Elkies28.K28Q011.datum297.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137352 : Fin 149155) 250753
    Elkies28.K28Q011.datum297.translatedRoot Elkies28.K28Q011.datum298.translatedRoot Elkies28.K28Q011.datum299.translatedRoot
    Elkies28.K28Q011.datum297.exponent Elkies28.K28Q011.datum298.exponent Elkies28.K28Q011.datum299.exponent
    Elkies28.K28Q011.datum297.root Elkies28.K28Q011.datum298.root Elkies28.K28Q011.datum299.root
    22114 22115 22116
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum297 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum297 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum297 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum298 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum298 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum298 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum299 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum299 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum299 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22116, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137352) =
      [(22114, 2), (22115, 2), (22116, 2)])

/-- Fully split scalar CSR row 137353, above 250807. -/
theorem row_137353 : ordinaryPi (FullData.A.row (137353 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 250807) := ⟨Elkies28.K28Q011.datum302.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137353 : Fin 149155) 250807
    Elkies28.K28Q011.datum302.translatedRoot Elkies28.K28Q011.datum303.translatedRoot Elkies28.K28Q011.datum304.translatedRoot
    Elkies28.K28Q011.datum302.exponent Elkies28.K28Q011.datum303.exponent Elkies28.K28Q011.datum304.exponent
    Elkies28.K28Q011.datum302.root Elkies28.K28Q011.datum303.root Elkies28.K28Q011.datum304.root
    22119 22120 22121
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum302 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum302 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum302 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum303 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum303 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum303 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum304 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum304 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum304 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22121, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137353) =
      [(22119, 2), (22120, 2), (22121, 2)])

/-- Fully split scalar CSR row 137354, above 250829. -/
theorem row_137354 : ordinaryPi (FullData.A.row (137354 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 250829) := ⟨Elkies28.K28Q011.datum306.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137354 : Fin 149155) 250829
    Elkies28.K28Q011.datum306.translatedRoot Elkies28.K28Q011.datum307.translatedRoot Elkies28.K28Q011.datum308.translatedRoot
    Elkies28.K28Q011.datum306.exponent Elkies28.K28Q011.datum307.exponent Elkies28.K28Q011.datum308.exponent
    Elkies28.K28Q011.datum306.root Elkies28.K28Q011.datum307.root Elkies28.K28Q011.datum308.root
    22123 22124 22125
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum306 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum306 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum306 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum307 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum307 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum307 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum308 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum308 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum308 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22125, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137354) =
      [(22123, 2), (22124, 2), (22125, 2)])

/-- Fully split scalar CSR row 137355, above 250871. -/
theorem row_137355 : ordinaryPi (FullData.A.row (137355 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 250871) := ⟨Elkies28.K28Q011.datum311.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137355 : Fin 149155) 250871
    Elkies28.K28Q011.datum311.translatedRoot Elkies28.K28Q011.datum312.translatedRoot Elkies28.K28Q011.datum313.translatedRoot
    Elkies28.K28Q011.datum311.exponent Elkies28.K28Q011.datum312.exponent Elkies28.K28Q011.datum313.exponent
    Elkies28.K28Q011.datum311.root Elkies28.K28Q011.datum312.root Elkies28.K28Q011.datum313.root
    22128 22129 22130
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum311 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum311 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum311 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum312 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum312 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum312 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum313 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum313 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum313 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22130, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137355) =
      [(22128, 2), (22129, 2), (22130, 2)])

/-- Fully split scalar CSR row 137356, above 250889. -/
theorem row_137356 : ordinaryPi (FullData.A.row (137356 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 250889) := ⟨Elkies28.K28Q011.datum314.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137356 : Fin 149155) 250889
    Elkies28.K28Q011.datum314.translatedRoot Elkies28.K28Q011.datum315.translatedRoot Elkies28.K28Q011.datum316.translatedRoot
    Elkies28.K28Q011.datum314.exponent Elkies28.K28Q011.datum315.exponent Elkies28.K28Q011.datum316.exponent
    Elkies28.K28Q011.datum314.root Elkies28.K28Q011.datum315.root Elkies28.K28Q011.datum316.root
    22131 22132 22133
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum314 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum314 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum314 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum315 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum315 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum315 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum316 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum316 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum316 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22133, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137356) =
      [(22131, 2), (22132, 2), (22133, 2)])

/-- Fully split scalar CSR row 137357, above 250969. -/
theorem row_137357 : ordinaryPi (FullData.A.row (137357 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 250969) := ⟨Elkies28.K28Q011.datum321.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137357 : Fin 149155) 250969
    Elkies28.K28Q011.datum321.translatedRoot Elkies28.K28Q011.datum322.translatedRoot Elkies28.K28Q011.datum323.translatedRoot
    Elkies28.K28Q011.datum321.exponent Elkies28.K28Q011.datum322.exponent Elkies28.K28Q011.datum323.exponent
    Elkies28.K28Q011.datum321.root Elkies28.K28Q011.datum322.root Elkies28.K28Q011.datum323.root
    22138 22139 22140
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum321 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum321 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum321 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum322 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum322 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum322 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum323 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum323 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum323 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22140, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137357) =
      [(22138, 2), (22139, 2), (22140, 2)])

/-- Fully split scalar CSR row 137358, above 251071. -/
theorem row_137358 : ordinaryPi (FullData.A.row (137358 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 251071) := ⟨Elkies28.K28Q011.datum328.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137358 : Fin 149155) 251071
    Elkies28.K28Q011.datum328.translatedRoot Elkies28.K28Q011.datum329.translatedRoot Elkies28.K28Q011.datum330.translatedRoot
    Elkies28.K28Q011.datum328.exponent Elkies28.K28Q011.datum329.exponent Elkies28.K28Q011.datum330.exponent
    Elkies28.K28Q011.datum328.root Elkies28.K28Q011.datum329.root Elkies28.K28Q011.datum330.root
    22145 22146 22147
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum328 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum328 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum328 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum329 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum329 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum329 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum330 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum330 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum330 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22147, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137358) =
      [(22145, 2), (22146, 2), (22147, 2)])

/-- Fully split scalar CSR row 137359, above 251219. -/
theorem row_137359 : ordinaryPi (FullData.A.row (137359 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 251219) := ⟨Elkies28.K28Q011.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137359 : Fin 149155) 251219
    Elkies28.K28Q011.datum343.translatedRoot Elkies28.K28Q011.datum344.translatedRoot Elkies28.K28Q011.datum345.translatedRoot
    Elkies28.K28Q011.datum343.exponent Elkies28.K28Q011.datum344.exponent Elkies28.K28Q011.datum345.exponent
    Elkies28.K28Q011.datum343.root Elkies28.K28Q011.datum344.root Elkies28.K28Q011.datum345.root
    22160 22161 22162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum343 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum343 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum343 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum344 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum344 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum344 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum345 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum345 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum345 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137359) =
      [(22160, 2), (22161, 2), (22162, 2)])

/-- Fully split scalar CSR row 137360, above 251261. -/
theorem row_137360 : ordinaryPi (FullData.A.row (137360 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 251261) := ⟨Elkies28.K28Q011.datum349.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137360 : Fin 149155) 251261
    Elkies28.K28Q011.datum349.translatedRoot Elkies28.K28Q011.datum350.translatedRoot Elkies28.K28Q011.datum351.translatedRoot
    Elkies28.K28Q011.datum349.exponent Elkies28.K28Q011.datum350.exponent Elkies28.K28Q011.datum351.exponent
    Elkies28.K28Q011.datum349.root Elkies28.K28Q011.datum350.root Elkies28.K28Q011.datum351.root
    22166 22167 22168
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum349 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum349 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum349 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum350 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum350 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum350 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22167, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum351 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum351 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum351 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22168, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137360) =
      [(22166, 2), (22167, 2), (22168, 2)])

/-- Fully split scalar CSR row 137361, above 251323. -/
theorem row_137361 : ordinaryPi (FullData.A.row (137361 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 251323) := ⟨Elkies28.K28Q011.datum354.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137361 : Fin 149155) 251323
    Elkies28.K28Q011.datum354.translatedRoot Elkies28.K28Q011.datum355.translatedRoot Elkies28.K28Q011.datum356.translatedRoot
    Elkies28.K28Q011.datum354.exponent Elkies28.K28Q011.datum355.exponent Elkies28.K28Q011.datum356.exponent
    Elkies28.K28Q011.datum354.root Elkies28.K28Q011.datum355.root Elkies28.K28Q011.datum356.root
    22171 22172 22173
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum354 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum354 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum354 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum355 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum355 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum355 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum356 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum356 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum356 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22173, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137361) =
      [(22171, 2), (22172, 2), (22173, 2)])

/-- Fully split scalar CSR row 137362, above 251347. -/
theorem row_137362 : ordinaryPi (FullData.A.row (137362 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 251347) := ⟨Elkies28.K28Q011.datum357.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137362 : Fin 149155) 251347
    Elkies28.K28Q011.datum357.translatedRoot Elkies28.K28Q011.datum358.translatedRoot Elkies28.K28Q011.datum359.translatedRoot
    Elkies28.K28Q011.datum357.exponent Elkies28.K28Q011.datum358.exponent Elkies28.K28Q011.datum359.exponent
    Elkies28.K28Q011.datum357.root Elkies28.K28Q011.datum358.root Elkies28.K28Q011.datum359.root
    22174 22175 22176
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum357 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum357 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum357 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum358 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum358 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum358 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum359 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum359 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum359 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22176, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137362) =
      [(22174, 2), (22175, 2), (22176, 2)])

/-- Fully split scalar CSR row 137363, above 251437. -/
theorem row_137363 : ordinaryPi (FullData.A.row (137363 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 251437) := ⟨Elkies28.K28Q011.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137363 : Fin 149155) 251437
    Elkies28.K28Q011.datum362.translatedRoot Elkies28.K28Q011.datum363.translatedRoot Elkies28.K28Q011.datum364.translatedRoot
    Elkies28.K28Q011.datum362.exponent Elkies28.K28Q011.datum363.exponent Elkies28.K28Q011.datum364.exponent
    Elkies28.K28Q011.datum362.root Elkies28.K28Q011.datum363.root Elkies28.K28Q011.datum364.root
    22179 22180 22181
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum362 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum362 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum362 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum363 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum363 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum363 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22180, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum364 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum364 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum364 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22181, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137363) =
      [(22179, 2), (22180, 2), (22181, 2)])

/-- Fully split scalar CSR row 137364, above 251483. -/
theorem row_137364 : ordinaryPi (FullData.A.row (137364 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 251483) := ⟨Elkies28.K28Q011.datum369.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137364 : Fin 149155) 251483
    Elkies28.K28Q011.datum369.translatedRoot Elkies28.K28Q011.datum370.translatedRoot Elkies28.K28Q011.datum371.translatedRoot
    Elkies28.K28Q011.datum369.exponent Elkies28.K28Q011.datum370.exponent Elkies28.K28Q011.datum371.exponent
    Elkies28.K28Q011.datum369.root Elkies28.K28Q011.datum370.root Elkies28.K28Q011.datum371.root
    22186 22187 22188
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum369 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum369 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum369 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum370 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum370 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum370 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum371 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum371 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum371 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22188, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137364) =
      [(22186, 2), (22187, 2), (22188, 2)])

/-- Fully split scalar CSR row 137365, above 251491. -/
theorem row_137365 : ordinaryPi (FullData.A.row (137365 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 251491) := ⟨Elkies28.K28Q011.datum372.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137365 : Fin 149155) 251491
    Elkies28.K28Q011.datum372.translatedRoot Elkies28.K28Q011.datum373.translatedRoot Elkies28.K28Q011.datum374.translatedRoot
    Elkies28.K28Q011.datum372.exponent Elkies28.K28Q011.datum373.exponent Elkies28.K28Q011.datum374.exponent
    Elkies28.K28Q011.datum372.root Elkies28.K28Q011.datum373.root Elkies28.K28Q011.datum374.root
    22189 22190 22191
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum372 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum372 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum372 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum373 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum373 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum373 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum374 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum374 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum374 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22191, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137365) =
      [(22189, 2), (22190, 2), (22191, 2)])

/-- Fully split scalar CSR row 137366, above 251539. -/
theorem row_137366 : ordinaryPi (FullData.A.row (137366 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 251539) := ⟨Elkies28.K28Q011.datum377.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137366 : Fin 149155) 251539
    Elkies28.K28Q011.datum377.translatedRoot Elkies28.K28Q011.datum378.translatedRoot Elkies28.K28Q011.datum379.translatedRoot
    Elkies28.K28Q011.datum377.exponent Elkies28.K28Q011.datum378.exponent Elkies28.K28Q011.datum379.exponent
    Elkies28.K28Q011.datum377.root Elkies28.K28Q011.datum378.root Elkies28.K28Q011.datum379.root
    22194 22195 22196
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum377 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum377 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum377 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum378 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum378 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum378 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum379 ∈ Elkies28.K28C110.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum379 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum379 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22196, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137366) =
      [(22194, 2), (22195, 2), (22196, 2)])

/-- Fully split scalar CSR row 137367, above 251917. -/
theorem row_137367 : ordinaryPi (FullData.A.row (137367 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 251917) := ⟨Elkies28.K28Q011.datum396.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137367 : Fin 149155) 251917
    Elkies28.K28Q011.datum396.translatedRoot Elkies28.K28Q011.datum397.translatedRoot Elkies28.K28Q011.datum398.translatedRoot
    Elkies28.K28Q011.datum396.exponent Elkies28.K28Q011.datum397.exponent Elkies28.K28Q011.datum398.exponent
    Elkies28.K28Q011.datum396.root Elkies28.K28Q011.datum397.root Elkies28.K28Q011.datum398.root
    22213 22214 22215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum396 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum396 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum396 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum397 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum397 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum397 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum398 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum398 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum398 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q011.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137367) =
      [(22213, 2), (22214, 2), (22215, 2)])

/-- Fully split scalar CSR row 137368, above 252013. -/
theorem row_137368 : ordinaryPi (FullData.A.row (137368 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 252013) := ⟨Elkies28.K28Q012.datum004.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137368 : Fin 149155) 252013
    Elkies28.K28Q012.datum004.translatedRoot Elkies28.K28Q012.datum005.translatedRoot Elkies28.K28Q012.datum006.translatedRoot
    Elkies28.K28Q012.datum004.exponent Elkies28.K28Q012.datum005.exponent Elkies28.K28Q012.datum006.exponent
    Elkies28.K28Q012.datum004.root Elkies28.K28Q012.datum005.root Elkies28.K28Q012.datum006.root
    22221 22222 22223
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum004 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum004 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum004 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum005 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum005 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum005 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum006 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum006 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum006 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22223, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137368) =
      [(22221, 2), (22222, 2), (22223, 2)])

/-- Fully split scalar CSR row 137369, above 252233. -/
theorem row_137369 : ordinaryPi (FullData.A.row (137369 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 252233) := ⟨Elkies28.K28Q012.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137369 : Fin 149155) 252233
    Elkies28.K28Q012.datum018.translatedRoot Elkies28.K28Q012.datum019.translatedRoot Elkies28.K28Q012.datum020.translatedRoot
    Elkies28.K28Q012.datum018.exponent Elkies28.K28Q012.datum019.exponent Elkies28.K28Q012.datum020.exponent
    Elkies28.K28Q012.datum018.root Elkies28.K28Q012.datum019.root Elkies28.K28Q012.datum020.root
    22235 22236 22237
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum018 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum018 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum018 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22235, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum019 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum019 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum019 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22236, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum020 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum020 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum020 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22237, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137369) =
      [(22235, 2), (22236, 2), (22237, 2)])

/-- Fully split scalar CSR row 137370, above 252359. -/
theorem row_137370 : ordinaryPi (FullData.A.row (137370 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 252359) := ⟨Elkies28.K28Q012.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137370 : Fin 149155) 252359
    Elkies28.K28Q012.datum026.translatedRoot Elkies28.K28Q012.datum027.translatedRoot Elkies28.K28Q012.datum028.translatedRoot
    Elkies28.K28Q012.datum026.exponent Elkies28.K28Q012.datum027.exponent Elkies28.K28Q012.datum028.exponent
    Elkies28.K28Q012.datum026.root Elkies28.K28Q012.datum027.root Elkies28.K28Q012.datum028.root
    22243 22244 22245
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum026 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum026 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum026 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum027 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum027 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum027 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum028 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum028 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum028 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22245, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137370) =
      [(22243, 2), (22244, 2), (22245, 2)])

/-- Fully split scalar CSR row 137371, above 252391. -/
theorem row_137371 : ordinaryPi (FullData.A.row (137371 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 252391) := ⟨Elkies28.K28Q012.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137371 : Fin 149155) 252391
    Elkies28.K28Q012.datum030.translatedRoot Elkies28.K28Q012.datum031.translatedRoot Elkies28.K28Q012.datum032.translatedRoot
    Elkies28.K28Q012.datum030.exponent Elkies28.K28Q012.datum031.exponent Elkies28.K28Q012.datum032.exponent
    Elkies28.K28Q012.datum030.root Elkies28.K28Q012.datum031.root Elkies28.K28Q012.datum032.root
    22247 22248 22249
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum030 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum030 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum030 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum031 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum031 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum031 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum032 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum032 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22249, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137371) =
      [(22247, 2), (22248, 2), (22249, 2)])

/-- Fully split scalar CSR row 137372, above 252559. -/
theorem row_137372 : ordinaryPi (FullData.A.row (137372 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 252559) := ⟨Elkies28.K28Q012.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137372 : Fin 149155) 252559
    Elkies28.K28Q012.datum039.translatedRoot Elkies28.K28Q012.datum040.translatedRoot Elkies28.K28Q012.datum041.translatedRoot
    Elkies28.K28Q012.datum039.exponent Elkies28.K28Q012.datum040.exponent Elkies28.K28Q012.datum041.exponent
    Elkies28.K28Q012.datum039.root Elkies28.K28Q012.datum040.root Elkies28.K28Q012.datum041.root
    22256 22257 22258
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum039 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum039 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum039 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum040 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum040 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum040 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22257, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum041 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum041 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum041 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22258, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137372) =
      [(22256, 2), (22257, 2), (22258, 2)])

/-- Fully split scalar CSR row 137373, above 252887. -/
theorem row_137373 : ordinaryPi (FullData.A.row (137373 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 252887) := ⟨Elkies28.K28Q012.datum060.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137373 : Fin 149155) 252887
    Elkies28.K28Q012.datum060.translatedRoot Elkies28.K28Q012.datum061.translatedRoot Elkies28.K28Q012.datum062.translatedRoot
    Elkies28.K28Q012.datum060.exponent Elkies28.K28Q012.datum061.exponent Elkies28.K28Q012.datum062.exponent
    Elkies28.K28Q012.datum060.root Elkies28.K28Q012.datum061.root Elkies28.K28Q012.datum062.root
    22277 22278 22279
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum060 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum060 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum060 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum061 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum061 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum061 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22278, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum062 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum062 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum062 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22279, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137373) =
      [(22277, 2), (22278, 2), (22279, 2)])

/-- Fully split scalar CSR row 137374, above 252919. -/
theorem row_137374 : ordinaryPi (FullData.A.row (137374 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 252919) := ⟨Elkies28.K28Q012.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137374 : Fin 149155) 252919
    Elkies28.K28Q012.datum067.translatedRoot Elkies28.K28Q012.datum068.translatedRoot Elkies28.K28Q012.datum069.translatedRoot
    Elkies28.K28Q012.datum067.exponent Elkies28.K28Q012.datum068.exponent Elkies28.K28Q012.datum069.exponent
    Elkies28.K28Q012.datum067.root Elkies28.K28Q012.datum068.root Elkies28.K28Q012.datum069.root
    22284 22285 22286
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum067 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum067 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum067 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum068 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum068 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum068 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22285, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum069 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum069 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum069 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22286, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137374) =
      [(22284, 2), (22285, 2), (22286, 2)])

/-- Fully split scalar CSR row 137375, above 253109. -/
theorem row_137375 : ordinaryPi (FullData.A.row (137375 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 253109) := ⟨Elkies28.K28Q012.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137375 : Fin 149155) 253109
    Elkies28.K28Q012.datum076.translatedRoot Elkies28.K28Q012.datum077.translatedRoot Elkies28.K28Q012.datum078.translatedRoot
    Elkies28.K28Q012.datum076.exponent Elkies28.K28Q012.datum077.exponent Elkies28.K28Q012.datum078.exponent
    Elkies28.K28Q012.datum076.root Elkies28.K28Q012.datum077.root Elkies28.K28Q012.datum078.root
    22293 22294 22295
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum076 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum076 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum076 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum077 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum077 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum077 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum078 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum078 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum078 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22295, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137375) =
      [(22293, 2), (22294, 2), (22295, 2)])

/-- Fully split scalar CSR row 137376, above 253343. -/
theorem row_137376 : ordinaryPi (FullData.A.row (137376 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 253343) := ⟨Elkies28.K28Q012.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137376 : Fin 149155) 253343
    Elkies28.K28Q012.datum083.translatedRoot Elkies28.K28Q012.datum084.translatedRoot Elkies28.K28Q012.datum085.translatedRoot
    Elkies28.K28Q012.datum083.exponent Elkies28.K28Q012.datum084.exponent Elkies28.K28Q012.datum085.exponent
    Elkies28.K28Q012.datum083.root Elkies28.K28Q012.datum084.root Elkies28.K28Q012.datum085.root
    22300 22301 22302
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum083 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum083 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum083 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum084 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum084 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum084 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum085 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum085 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum085 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22302, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137376) =
      [(22300, 2), (22301, 2), (22302, 2)])

/-- Fully split scalar CSR row 137377, above 253369. -/
theorem row_137377 : ordinaryPi (FullData.A.row (137377 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 253369) := ⟨Elkies28.K28Q012.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137377 : Fin 149155) 253369
    Elkies28.K28Q012.datum087.translatedRoot Elkies28.K28Q012.datum088.translatedRoot Elkies28.K28Q012.datum089.translatedRoot
    Elkies28.K28Q012.datum087.exponent Elkies28.K28Q012.datum088.exponent Elkies28.K28Q012.datum089.exponent
    Elkies28.K28Q012.datum087.root Elkies28.K28Q012.datum088.root Elkies28.K28Q012.datum089.root
    22304 22305 22306
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum087 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum087 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum087 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum088 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum088 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum088 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum089 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum089 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum089 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22306, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137377) =
      [(22304, 2), (22305, 2), (22306, 2)])

/-- Fully split scalar CSR row 137378, above 253447. -/
theorem row_137378 : ordinaryPi (FullData.A.row (137378 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 253447) := ⟨Elkies28.K28Q012.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137378 : Fin 149155) 253447
    Elkies28.K28Q012.datum091.translatedRoot Elkies28.K28Q012.datum092.translatedRoot Elkies28.K28Q012.datum093.translatedRoot
    Elkies28.K28Q012.datum091.exponent Elkies28.K28Q012.datum092.exponent Elkies28.K28Q012.datum093.exponent
    Elkies28.K28Q012.datum091.root Elkies28.K28Q012.datum092.root Elkies28.K28Q012.datum093.root
    22308 22309 22310
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum091 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum091 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum091 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum092 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum092 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum092 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum093 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum093 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum093 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22310, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137378) =
      [(22308, 2), (22309, 2), (22310, 2)])

/-- Fully split scalar CSR row 137379, above 253493. -/
theorem row_137379 : ordinaryPi (FullData.A.row (137379 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 253493) := ⟨Elkies28.K28Q012.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137379 : Fin 149155) 253493
    Elkies28.K28Q012.datum095.translatedRoot Elkies28.K28Q012.datum096.translatedRoot Elkies28.K28Q012.datum097.translatedRoot
    Elkies28.K28Q012.datum095.exponent Elkies28.K28Q012.datum096.exponent Elkies28.K28Q012.datum097.exponent
    Elkies28.K28Q012.datum095.root Elkies28.K28Q012.datum096.root Elkies28.K28Q012.datum097.root
    22312 22313 22314
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum095 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum095 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum095 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum096 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum096 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum096 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum097 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum097 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum097 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22314, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137379) =
      [(22312, 2), (22313, 2), (22314, 2)])

/-- Fully split scalar CSR row 137380, above 253537. -/
theorem row_137380 : ordinaryPi (FullData.A.row (137380 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 253537) := ⟨Elkies28.K28Q012.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137380 : Fin 149155) 253537
    Elkies28.K28Q012.datum099.translatedRoot Elkies28.K28Q012.datum100.translatedRoot Elkies28.K28Q012.datum101.translatedRoot
    Elkies28.K28Q012.datum099.exponent Elkies28.K28Q012.datum100.exponent Elkies28.K28Q012.datum101.exponent
    Elkies28.K28Q012.datum099.root Elkies28.K28Q012.datum100.root Elkies28.K28Q012.datum101.root
    22316 22317 22318
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum099 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum099 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum099 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum100 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum100 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum100 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22317, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum101 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum101 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum101 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22318, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137380) =
      [(22316, 2), (22317, 2), (22318, 2)])

/-- Fully split scalar CSR row 137381, above 253553. -/
theorem row_137381 : ordinaryPi (FullData.A.row (137381 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 253553) := ⟨Elkies28.K28Q012.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137381 : Fin 149155) 253553
    Elkies28.K28Q012.datum103.translatedRoot Elkies28.K28Q012.datum104.translatedRoot Elkies28.K28Q012.datum105.translatedRoot
    Elkies28.K28Q012.datum103.exponent Elkies28.K28Q012.datum104.exponent Elkies28.K28Q012.datum105.exponent
    Elkies28.K28Q012.datum103.root Elkies28.K28Q012.datum104.root Elkies28.K28Q012.datum105.root
    22320 22321 22322
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum103 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum103 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum103 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum104 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum104 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum104 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum105 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum105 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum105 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22322, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137381) =
      [(22320, 2), (22321, 2), (22322, 2)])

/-- Fully split scalar CSR row 137382, above 253609. -/
theorem row_137382 : ordinaryPi (FullData.A.row (137382 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 253609) := ⟨Elkies28.K28Q012.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137382 : Fin 149155) 253609
    Elkies28.K28Q012.datum108.translatedRoot Elkies28.K28Q012.datum109.translatedRoot Elkies28.K28Q012.datum110.translatedRoot
    Elkies28.K28Q012.datum108.exponent Elkies28.K28Q012.datum109.exponent Elkies28.K28Q012.datum110.exponent
    Elkies28.K28Q012.datum108.root Elkies28.K28Q012.datum109.root Elkies28.K28Q012.datum110.root
    22325 22326 22327
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum108 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum108 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum108 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum109 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum109 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum109 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum110 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum110 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum110 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22327, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137382) =
      [(22325, 2), (22326, 2), (22327, 2)])

/-- Fully split scalar CSR row 137383, above 253633. -/
theorem row_137383 : ordinaryPi (FullData.A.row (137383 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 253633) := ⟨Elkies28.K28Q012.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137383 : Fin 149155) 253633
    Elkies28.K28Q012.datum112.translatedRoot Elkies28.K28Q012.datum113.translatedRoot Elkies28.K28Q012.datum114.translatedRoot
    Elkies28.K28Q012.datum112.exponent Elkies28.K28Q012.datum113.exponent Elkies28.K28Q012.datum114.exponent
    Elkies28.K28Q012.datum112.root Elkies28.K28Q012.datum113.root Elkies28.K28Q012.datum114.root
    22329 22330 22331
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum112 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum112 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum112 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum113 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum113 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum113 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum114 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum114 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum114 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22331, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137383) =
      [(22329, 2), (22330, 2), (22331, 2)])

/-- Fully split scalar CSR row 137384, above 253681. -/
theorem row_137384 : ordinaryPi (FullData.A.row (137384 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 253681) := ⟨Elkies28.K28Q012.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137384 : Fin 149155) 253681
    Elkies28.K28Q012.datum117.translatedRoot Elkies28.K28Q012.datum118.translatedRoot Elkies28.K28Q012.datum119.translatedRoot
    Elkies28.K28Q012.datum117.exponent Elkies28.K28Q012.datum118.exponent Elkies28.K28Q012.datum119.exponent
    Elkies28.K28Q012.datum117.root Elkies28.K28Q012.datum118.root Elkies28.K28Q012.datum119.root
    22334 22335 22336
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum117 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum117 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum117 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22334, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum118 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum118 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum118 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum119 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum119 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum119 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22336, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137384) =
      [(22334, 2), (22335, 2), (22336, 2)])

/-- Fully split scalar CSR row 137385, above 253853. -/
theorem row_137385 : ordinaryPi (FullData.A.row (137385 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 253853) := ⟨Elkies28.K28Q012.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137385 : Fin 149155) 253853
    Elkies28.K28Q012.datum131.translatedRoot Elkies28.K28Q012.datum132.translatedRoot Elkies28.K28Q012.datum133.translatedRoot
    Elkies28.K28Q012.datum131.exponent Elkies28.K28Q012.datum132.exponent Elkies28.K28Q012.datum133.exponent
    Elkies28.K28Q012.datum131.root Elkies28.K28Q012.datum132.root Elkies28.K28Q012.datum133.root
    22348 22349 22350
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum131 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum131 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum131 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum132 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum132 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum132 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22349, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum133 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum133 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum133 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22350, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137385) =
      [(22348, 2), (22349, 2), (22350, 2)])

/-- Fully split scalar CSR row 137386, above 253909. -/
theorem row_137386 : ordinaryPi (FullData.A.row (137386 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 253909) := ⟨Elkies28.K28Q012.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137386 : Fin 149155) 253909
    Elkies28.K28Q012.datum138.translatedRoot Elkies28.K28Q012.datum139.translatedRoot Elkies28.K28Q012.datum140.translatedRoot
    Elkies28.K28Q012.datum138.exponent Elkies28.K28Q012.datum139.exponent Elkies28.K28Q012.datum140.exponent
    Elkies28.K28Q012.datum138.root Elkies28.K28Q012.datum139.root Elkies28.K28Q012.datum140.root
    22355 22356 22357
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum138 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum138 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum138 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum139 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum139 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum139 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum140 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum140 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum140 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22357, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137386) =
      [(22355, 2), (22356, 2), (22357, 2)])

/-- Fully split scalar CSR row 137387, above 253949. -/
theorem row_137387 : ordinaryPi (FullData.A.row (137387 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 253949) := ⟨Elkies28.K28Q012.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137387 : Fin 149155) 253949
    Elkies28.K28Q012.datum141.translatedRoot Elkies28.K28Q012.datum142.translatedRoot Elkies28.K28Q012.datum143.translatedRoot
    Elkies28.K28Q012.datum141.exponent Elkies28.K28Q012.datum142.exponent Elkies28.K28Q012.datum143.exponent
    Elkies28.K28Q012.datum141.root Elkies28.K28Q012.datum142.root Elkies28.K28Q012.datum143.root
    22358 22359 22360
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum141 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum141 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum141 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum142 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum142 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum142 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum143 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum143 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum143 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22360, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137387) =
      [(22358, 2), (22359, 2), (22360, 2)])

/-- Fully split scalar CSR row 137388, above 254281. -/
theorem row_137388 : ordinaryPi (FullData.A.row (137388 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 254281) := ⟨Elkies28.K28Q012.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137388 : Fin 149155) 254281
    Elkies28.K28Q012.datum160.translatedRoot Elkies28.K28Q012.datum161.translatedRoot Elkies28.K28Q012.datum162.translatedRoot
    Elkies28.K28Q012.datum160.exponent Elkies28.K28Q012.datum161.exponent Elkies28.K28Q012.datum162.exponent
    Elkies28.K28Q012.datum160.root Elkies28.K28Q012.datum161.root Elkies28.K28Q012.datum162.root
    22377 22378 22379
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum160 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum160 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum160 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum161 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum161 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum161 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum162 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum162 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum162 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22379, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137388) =
      [(22377, 2), (22378, 2), (22379, 2)])

/-- Fully split scalar CSR row 137389, above 254413. -/
theorem row_137389 : ordinaryPi (FullData.A.row (137389 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 254413) := ⟨Elkies28.K28Q012.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137389 : Fin 149155) 254413
    Elkies28.K28Q012.datum170.translatedRoot Elkies28.K28Q012.datum171.translatedRoot Elkies28.K28Q012.datum172.translatedRoot
    Elkies28.K28Q012.datum170.exponent Elkies28.K28Q012.datum171.exponent Elkies28.K28Q012.datum172.exponent
    Elkies28.K28Q012.datum170.root Elkies28.K28Q012.datum171.root Elkies28.K28Q012.datum172.root
    22387 22388 22389
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum170 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum170 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum170 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22387, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum171 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum171 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum171 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22388, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum172 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum172 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum172 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22389, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137389) =
      [(22387, 2), (22388, 2), (22389, 2)])

/-- Fully split scalar CSR row 137390, above 254437. -/
theorem row_137390 : ordinaryPi (FullData.A.row (137390 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 254437) := ⟨Elkies28.K28Q012.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137390 : Fin 149155) 254437
    Elkies28.K28Q012.datum173.translatedRoot Elkies28.K28Q012.datum174.translatedRoot Elkies28.K28Q012.datum175.translatedRoot
    Elkies28.K28Q012.datum173.exponent Elkies28.K28Q012.datum174.exponent Elkies28.K28Q012.datum175.exponent
    Elkies28.K28Q012.datum173.root Elkies28.K28Q012.datum174.root Elkies28.K28Q012.datum175.root
    22390 22391 22392
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum173 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum173 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum173 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum174 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum174 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum174 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum175 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum175 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum175 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22392, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137390) =
      [(22390, 2), (22391, 2), (22392, 2)])

/-- Fully split scalar CSR row 137391, above 254593. -/
theorem row_137391 : ordinaryPi (FullData.A.row (137391 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 254593) := ⟨Elkies28.K28Q012.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137391 : Fin 149155) 254593
    Elkies28.K28Q012.datum181.translatedRoot Elkies28.K28Q012.datum182.translatedRoot Elkies28.K28Q012.datum183.translatedRoot
    Elkies28.K28Q012.datum181.exponent Elkies28.K28Q012.datum182.exponent Elkies28.K28Q012.datum183.exponent
    Elkies28.K28Q012.datum181.root Elkies28.K28Q012.datum182.root Elkies28.K28Q012.datum183.root
    22398 22399 22400
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum181 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum181 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum181 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum182 ∈ Elkies28.K28C111.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum182 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum182 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum183 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum183 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum183 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22400, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137391) =
      [(22398, 2), (22399, 2), (22400, 2)])

/-- Fully split scalar CSR row 137392, above 254627. -/
theorem row_137392 : ordinaryPi (FullData.A.row (137392 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 254627) := ⟨Elkies28.K28Q012.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137392 : Fin 149155) 254627
    Elkies28.K28Q012.datum185.translatedRoot Elkies28.K28Q012.datum186.translatedRoot Elkies28.K28Q012.datum187.translatedRoot
    Elkies28.K28Q012.datum185.exponent Elkies28.K28Q012.datum186.exponent Elkies28.K28Q012.datum187.exponent
    Elkies28.K28Q012.datum185.root Elkies28.K28Q012.datum186.root Elkies28.K28Q012.datum187.root
    22402 22403 22404
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum185 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum185 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum185 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum186 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum186 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum186 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum187 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum187 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum187 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22404, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137392) =
      [(22402, 2), (22403, 2), (22404, 2)])

/-- Fully split scalar CSR row 137393, above 254729. -/
theorem row_137393 : ordinaryPi (FullData.A.row (137393 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 254729) := ⟨Elkies28.K28Q012.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137393 : Fin 149155) 254729
    Elkies28.K28Q012.datum190.translatedRoot Elkies28.K28Q012.datum191.translatedRoot Elkies28.K28Q012.datum192.translatedRoot
    Elkies28.K28Q012.datum190.exponent Elkies28.K28Q012.datum191.exponent Elkies28.K28Q012.datum192.exponent
    Elkies28.K28Q012.datum190.root Elkies28.K28Q012.datum191.root Elkies28.K28Q012.datum192.root
    22407 22408 22409
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum190 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum190 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum190 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum191 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum191 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum191 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum192 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum192 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum192 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22409, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137393) =
      [(22407, 2), (22408, 2), (22409, 2)])

/-- Fully split scalar CSR row 137394, above 254869. -/
theorem row_137394 : ordinaryPi (FullData.A.row (137394 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 254869) := ⟨Elkies28.K28Q012.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137394 : Fin 149155) 254869
    Elkies28.K28Q012.datum198.translatedRoot Elkies28.K28Q012.datum199.translatedRoot Elkies28.K28Q012.datum200.translatedRoot
    Elkies28.K28Q012.datum198.exponent Elkies28.K28Q012.datum199.exponent Elkies28.K28Q012.datum200.exponent
    Elkies28.K28Q012.datum198.root Elkies28.K28Q012.datum199.root Elkies28.K28Q012.datum200.root
    22415 22416 22417
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum198 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum198 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum198 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum199 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum199 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum199 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum200 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum200 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum200 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22417, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137394) =
      [(22415, 2), (22416, 2), (22417, 2)])

/-- Fully split scalar CSR row 137395, above 254879. -/
theorem row_137395 : ordinaryPi (FullData.A.row (137395 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 254879) := ⟨Elkies28.K28Q012.datum202.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137395 : Fin 149155) 254879
    Elkies28.K28Q012.datum202.translatedRoot Elkies28.K28Q012.datum203.translatedRoot Elkies28.K28Q012.datum204.translatedRoot
    Elkies28.K28Q012.datum202.exponent Elkies28.K28Q012.datum203.exponent Elkies28.K28Q012.datum204.exponent
    Elkies28.K28Q012.datum202.root Elkies28.K28Q012.datum203.root Elkies28.K28Q012.datum204.root
    22419 22420 22421
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum202 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum202 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum202 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum203 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum203 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum203 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum204 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum204 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum204 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22421, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137395) =
      [(22419, 2), (22420, 2), (22421, 2)])

/-- Fully split scalar CSR row 137396, above 254899. -/
theorem row_137396 : ordinaryPi (FullData.A.row (137396 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 254899) := ⟨Elkies28.K28Q012.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137396 : Fin 149155) 254899
    Elkies28.K28Q012.datum206.translatedRoot Elkies28.K28Q012.datum207.translatedRoot Elkies28.K28Q012.datum208.translatedRoot
    Elkies28.K28Q012.datum206.exponent Elkies28.K28Q012.datum207.exponent Elkies28.K28Q012.datum208.exponent
    Elkies28.K28Q012.datum206.root Elkies28.K28Q012.datum207.root Elkies28.K28Q012.datum208.root
    22423 22424 22425
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum206 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum206 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum206 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum207 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum207 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum207 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum208 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum208 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum208 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22425, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137396) =
      [(22423, 2), (22424, 2), (22425, 2)])

/-- Fully split scalar CSR row 137397, above 254929. -/
theorem row_137397 : ordinaryPi (FullData.A.row (137397 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 254929) := ⟨Elkies28.K28Q012.datum210.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137397 : Fin 149155) 254929
    Elkies28.K28Q012.datum210.translatedRoot Elkies28.K28Q012.datum211.translatedRoot Elkies28.K28Q012.datum212.translatedRoot
    Elkies28.K28Q012.datum210.exponent Elkies28.K28Q012.datum211.exponent Elkies28.K28Q012.datum212.exponent
    Elkies28.K28Q012.datum210.root Elkies28.K28Q012.datum211.root Elkies28.K28Q012.datum212.root
    22427 22428 22429
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum210 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum210 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum210 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum211 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum211 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum211 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum212 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum212 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum212 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22429, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137397) =
      [(22427, 2), (22428, 2), (22429, 2)])

/-- Fully split scalar CSR row 137398, above 254941. -/
theorem row_137398 : ordinaryPi (FullData.A.row (137398 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 254941) := ⟨Elkies28.K28Q012.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137398 : Fin 149155) 254941
    Elkies28.K28Q012.datum213.translatedRoot Elkies28.K28Q012.datum214.translatedRoot Elkies28.K28Q012.datum215.translatedRoot
    Elkies28.K28Q012.datum213.exponent Elkies28.K28Q012.datum214.exponent Elkies28.K28Q012.datum215.exponent
    Elkies28.K28Q012.datum213.root Elkies28.K28Q012.datum214.root Elkies28.K28Q012.datum215.root
    22430 22431 22432
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum213 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum213 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum213 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum214 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum214 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum214 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum215 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum215 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum215 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22432, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137398) =
      [(22430, 2), (22431, 2), (22432, 2)])

/-- Fully split scalar CSR row 137399, above 254963. -/
theorem row_137399 : ordinaryPi (FullData.A.row (137399 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 254963) := ⟨Elkies28.K28Q012.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137399 : Fin 149155) 254963
    Elkies28.K28Q012.datum217.translatedRoot Elkies28.K28Q012.datum218.translatedRoot Elkies28.K28Q012.datum219.translatedRoot
    Elkies28.K28Q012.datum217.exponent Elkies28.K28Q012.datum218.exponent Elkies28.K28Q012.datum219.exponent
    Elkies28.K28Q012.datum217.root Elkies28.K28Q012.datum218.root Elkies28.K28Q012.datum219.root
    22434 22435 22436
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum217 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum217 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum217 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22434, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum218 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum218 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum218 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum219 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum219 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum219 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22436, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137399) =
      [(22434, 2), (22435, 2), (22436, 2)])

/-- Fully split scalar CSR row 137400, above 255023. -/
theorem row_137400 : ordinaryPi (FullData.A.row (137400 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 255023) := ⟨Elkies28.K28Q012.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137400 : Fin 149155) 255023
    Elkies28.K28Q012.datum224.translatedRoot Elkies28.K28Q012.datum225.translatedRoot Elkies28.K28Q012.datum226.translatedRoot
    Elkies28.K28Q012.datum224.exponent Elkies28.K28Q012.datum225.exponent Elkies28.K28Q012.datum226.exponent
    Elkies28.K28Q012.datum224.root Elkies28.K28Q012.datum225.root Elkies28.K28Q012.datum226.root
    22441 22442 22443
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum224 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum224 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum224 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum225 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum225 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum225 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum226 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum226 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum226 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22443, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137400) =
      [(22441, 2), (22442, 2), (22443, 2)])

/-- Fully split scalar CSR row 137401, above 255083. -/
theorem row_137401 : ordinaryPi (FullData.A.row (137401 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 255083) := ⟨Elkies28.K28Q012.datum231.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137401 : Fin 149155) 255083
    Elkies28.K28Q012.datum231.translatedRoot Elkies28.K28Q012.datum232.translatedRoot Elkies28.K28Q012.datum233.translatedRoot
    Elkies28.K28Q012.datum231.exponent Elkies28.K28Q012.datum232.exponent Elkies28.K28Q012.datum233.exponent
    Elkies28.K28Q012.datum231.root Elkies28.K28Q012.datum232.root Elkies28.K28Q012.datum233.root
    22448 22449 22450
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum231 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum231 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum231 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum232 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum232 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum232 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum233 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum233 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum233 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22450, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137401) =
      [(22448, 2), (22449, 2), (22450, 2)])

/-- Fully split scalar CSR row 137402, above 255121. -/
theorem row_137402 : ordinaryPi (FullData.A.row (137402 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 255121) := ⟨Elkies28.K28Q012.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137402 : Fin 149155) 255121
    Elkies28.K28Q012.datum236.translatedRoot Elkies28.K28Q012.datum237.translatedRoot Elkies28.K28Q012.datum238.translatedRoot
    Elkies28.K28Q012.datum236.exponent Elkies28.K28Q012.datum237.exponent Elkies28.K28Q012.datum238.exponent
    Elkies28.K28Q012.datum236.root Elkies28.K28Q012.datum237.root Elkies28.K28Q012.datum238.root
    22453 22454 22455
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum236 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum236 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum236 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum237 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum237 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum237 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum238 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum238 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum238 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22455, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137402) =
      [(22453, 2), (22454, 2), (22455, 2)])

/-- Fully split scalar CSR row 137403, above 255191. -/
theorem row_137403 : ordinaryPi (FullData.A.row (137403 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 255191) := ⟨Elkies28.K28Q012.datum243.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137403 : Fin 149155) 255191
    Elkies28.K28Q012.datum243.translatedRoot Elkies28.K28Q012.datum244.translatedRoot Elkies28.K28Q012.datum245.translatedRoot
    Elkies28.K28Q012.datum243.exponent Elkies28.K28Q012.datum244.exponent Elkies28.K28Q012.datum245.exponent
    Elkies28.K28Q012.datum243.root Elkies28.K28Q012.datum244.root Elkies28.K28Q012.datum245.root
    22460 22461 22462
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum243 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum243 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum243 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum244 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum244 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum244 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum245 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum245 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum245 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22462, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137403) =
      [(22460, 2), (22461, 2), (22462, 2)])

/-- Fully split scalar CSR row 137404, above 255239. -/
theorem row_137404 : ordinaryPi (FullData.A.row (137404 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 255239) := ⟨Elkies28.K28Q012.datum250.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137404 : Fin 149155) 255239
    Elkies28.K28Q012.datum250.translatedRoot Elkies28.K28Q012.datum251.translatedRoot Elkies28.K28Q012.datum252.translatedRoot
    Elkies28.K28Q012.datum250.exponent Elkies28.K28Q012.datum251.exponent Elkies28.K28Q012.datum252.exponent
    Elkies28.K28Q012.datum250.root Elkies28.K28Q012.datum251.root Elkies28.K28Q012.datum252.root
    22467 22468 22469
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum250 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum250 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum250 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum251 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum251 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum251 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum252 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum252 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum252 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22469, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137404) =
      [(22467, 2), (22468, 2), (22469, 2)])

/-- Fully split scalar CSR row 137405, above 255247. -/
theorem row_137405 : ordinaryPi (FullData.A.row (137405 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 255247) := ⟨Elkies28.K28Q012.datum253.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137405 : Fin 149155) 255247
    Elkies28.K28Q012.datum253.translatedRoot Elkies28.K28Q012.datum254.translatedRoot Elkies28.K28Q012.datum255.translatedRoot
    Elkies28.K28Q012.datum253.exponent Elkies28.K28Q012.datum254.exponent Elkies28.K28Q012.datum255.exponent
    Elkies28.K28Q012.datum253.root Elkies28.K28Q012.datum254.root Elkies28.K28Q012.datum255.root
    22470 22471 22472
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum253 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum253 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum253 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22470, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum254 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum254 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum254 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum255 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum255 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum255 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22472, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137405) =
      [(22470, 2), (22471, 2), (22472, 2)])

/-- Fully split scalar CSR row 137406, above 255313. -/
theorem row_137406 : ordinaryPi (FullData.A.row (137406 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 255313) := ⟨Elkies28.K28Q012.datum257.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137406 : Fin 149155) 255313
    Elkies28.K28Q012.datum257.translatedRoot Elkies28.K28Q012.datum258.translatedRoot Elkies28.K28Q012.datum259.translatedRoot
    Elkies28.K28Q012.datum257.exponent Elkies28.K28Q012.datum258.exponent Elkies28.K28Q012.datum259.exponent
    Elkies28.K28Q012.datum257.root Elkies28.K28Q012.datum258.root Elkies28.K28Q012.datum259.root
    22474 22475 22476
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum257 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum257 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum257 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum258 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum258 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum258 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum259 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum259 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum259 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22476, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137406) =
      [(22474, 2), (22475, 2), (22476, 2)])

/-- Fully split scalar CSR row 137407, above 255329. -/
theorem row_137407 : ordinaryPi (FullData.A.row (137407 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 255329) := ⟨Elkies28.K28Q012.datum260.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137407 : Fin 149155) 255329
    Elkies28.K28Q012.datum260.translatedRoot Elkies28.K28Q012.datum261.translatedRoot Elkies28.K28Q012.datum262.translatedRoot
    Elkies28.K28Q012.datum260.exponent Elkies28.K28Q012.datum261.exponent Elkies28.K28Q012.datum262.exponent
    Elkies28.K28Q012.datum260.root Elkies28.K28Q012.datum261.root Elkies28.K28Q012.datum262.root
    22477 22478 22479
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum260 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum260 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum260 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22477, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum261 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum261 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum261 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum262 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum262 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum262 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22479, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137407) =
      [(22477, 2), (22478, 2), (22479, 2)])

/-- Fully split scalar CSR row 137408, above 255443. -/
theorem row_137408 : ordinaryPi (FullData.A.row (137408 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 255443) := ⟨Elkies28.K28Q012.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137408 : Fin 149155) 255443
    Elkies28.K28Q012.datum266.translatedRoot Elkies28.K28Q012.datum267.translatedRoot Elkies28.K28Q012.datum268.translatedRoot
    Elkies28.K28Q012.datum266.exponent Elkies28.K28Q012.datum267.exponent Elkies28.K28Q012.datum268.exponent
    Elkies28.K28Q012.datum266.root Elkies28.K28Q012.datum267.root Elkies28.K28Q012.datum268.root
    22483 22484 22485
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum266 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum266 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum266 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum267 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum267 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum267 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum268 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum268 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum268 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22485, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137408) =
      [(22483, 2), (22484, 2), (22485, 2)])

/-- Fully split scalar CSR row 137409, above 255499. -/
theorem row_137409 : ordinaryPi (FullData.A.row (137409 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 255499) := ⟨Elkies28.K28Q012.datum273.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137409 : Fin 149155) 255499
    Elkies28.K28Q012.datum273.translatedRoot Elkies28.K28Q012.datum274.translatedRoot Elkies28.K28Q012.datum275.translatedRoot
    Elkies28.K28Q012.datum273.exponent Elkies28.K28Q012.datum274.exponent Elkies28.K28Q012.datum275.exponent
    Elkies28.K28Q012.datum273.root Elkies28.K28Q012.datum274.root Elkies28.K28Q012.datum275.root
    22490 22491 22492
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum273 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum273 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum273 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22490, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum274 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum274 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum274 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22491, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum275 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum275 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum275 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22492, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137409) =
      [(22490, 2), (22491, 2), (22492, 2)])

/-- Fully split scalar CSR row 137410, above 255503. -/
theorem row_137410 : ordinaryPi (FullData.A.row (137410 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 255503) := ⟨Elkies28.K28Q012.datum276.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137410 : Fin 149155) 255503
    Elkies28.K28Q012.datum276.translatedRoot Elkies28.K28Q012.datum277.translatedRoot Elkies28.K28Q012.datum278.translatedRoot
    Elkies28.K28Q012.datum276.exponent Elkies28.K28Q012.datum277.exponent Elkies28.K28Q012.datum278.exponent
    Elkies28.K28Q012.datum276.root Elkies28.K28Q012.datum277.root Elkies28.K28Q012.datum278.root
    22493 22494 22495
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum276 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum276 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum276 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22493, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum277 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum277 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum277 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum278 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum278 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum278 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22495, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137410) =
      [(22493, 2), (22494, 2), (22495, 2)])

/-- Fully split scalar CSR row 137411, above 255637. -/
theorem row_137411 : ordinaryPi (FullData.A.row (137411 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 255637) := ⟨Elkies28.K28Q012.datum282.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137411 : Fin 149155) 255637
    Elkies28.K28Q012.datum282.translatedRoot Elkies28.K28Q012.datum283.translatedRoot Elkies28.K28Q012.datum284.translatedRoot
    Elkies28.K28Q012.datum282.exponent Elkies28.K28Q012.datum283.exponent Elkies28.K28Q012.datum284.exponent
    Elkies28.K28Q012.datum282.root Elkies28.K28Q012.datum283.root Elkies28.K28Q012.datum284.root
    22499 22500 22501
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum282 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum282 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum282 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum283 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum283 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum283 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum284 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum284 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum284 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22501, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137411) =
      [(22499, 2), (22500, 2), (22501, 2)])

/-- Fully split scalar CSR row 137412, above 255653. -/
theorem row_137412 : ordinaryPi (FullData.A.row (137412 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 255653) := ⟨Elkies28.K28Q012.datum286.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137412 : Fin 149155) 255653
    Elkies28.K28Q012.datum286.translatedRoot Elkies28.K28Q012.datum287.translatedRoot Elkies28.K28Q012.datum288.translatedRoot
    Elkies28.K28Q012.datum286.exponent Elkies28.K28Q012.datum287.exponent Elkies28.K28Q012.datum288.exponent
    Elkies28.K28Q012.datum286.root Elkies28.K28Q012.datum287.root Elkies28.K28Q012.datum288.root
    22503 22504 22505
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum286 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum286 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum286 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum287 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum287 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum287 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum288 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum288 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum288 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22505, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137412) =
      [(22503, 2), (22504, 2), (22505, 2)])

/-- Fully split scalar CSR row 137413, above 255667. -/
theorem row_137413 : ordinaryPi (FullData.A.row (137413 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 255667) := ⟨Elkies28.K28Q012.datum289.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137413 : Fin 149155) 255667
    Elkies28.K28Q012.datum289.translatedRoot Elkies28.K28Q012.datum290.translatedRoot Elkies28.K28Q012.datum291.translatedRoot
    Elkies28.K28Q012.datum289.exponent Elkies28.K28Q012.datum290.exponent Elkies28.K28Q012.datum291.exponent
    Elkies28.K28Q012.datum289.root Elkies28.K28Q012.datum290.root Elkies28.K28Q012.datum291.root
    22506 22507 22508
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum289 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum289 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum289 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum290 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum290 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum290 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum291 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum291 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum291 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22508, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137413) =
      [(22506, 2), (22507, 2), (22508, 2)])

/-- Fully split scalar CSR row 137414, above 255763. -/
theorem row_137414 : ordinaryPi (FullData.A.row (137414 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 255763) := ⟨Elkies28.K28Q012.datum295.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137414 : Fin 149155) 255763
    Elkies28.K28Q012.datum295.translatedRoot Elkies28.K28Q012.datum296.translatedRoot Elkies28.K28Q012.datum297.translatedRoot
    Elkies28.K28Q012.datum295.exponent Elkies28.K28Q012.datum296.exponent Elkies28.K28Q012.datum297.exponent
    Elkies28.K28Q012.datum295.root Elkies28.K28Q012.datum296.root Elkies28.K28Q012.datum297.root
    22512 22513 22514
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum295 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum295 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum295 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum296 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum296 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum296 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum297 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum297 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum297 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22514, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137414) =
      [(22512, 2), (22513, 2), (22514, 2)])

/-- Fully split scalar CSR row 137415, above 255767. -/
theorem row_137415 : ordinaryPi (FullData.A.row (137415 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 255767) := ⟨Elkies28.K28Q012.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137415 : Fin 149155) 255767
    Elkies28.K28Q012.datum298.translatedRoot Elkies28.K28Q012.datum299.translatedRoot Elkies28.K28Q012.datum300.translatedRoot
    Elkies28.K28Q012.datum298.exponent Elkies28.K28Q012.datum299.exponent Elkies28.K28Q012.datum300.exponent
    Elkies28.K28Q012.datum298.root Elkies28.K28Q012.datum299.root Elkies28.K28Q012.datum300.root
    22515 22516 22517
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum298 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum298 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum298 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum299 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum299 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum299 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum300 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum300 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum300 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22517, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137415) =
      [(22515, 2), (22516, 2), (22517, 2)])

/-- Fully split scalar CSR row 137416, above 255851. -/
theorem row_137416 : ordinaryPi (FullData.A.row (137416 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 255851) := ⟨Elkies28.K28Q012.datum303.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137416 : Fin 149155) 255851
    Elkies28.K28Q012.datum303.translatedRoot Elkies28.K28Q012.datum304.translatedRoot Elkies28.K28Q012.datum305.translatedRoot
    Elkies28.K28Q012.datum303.exponent Elkies28.K28Q012.datum304.exponent Elkies28.K28Q012.datum305.exponent
    Elkies28.K28Q012.datum303.root Elkies28.K28Q012.datum304.root Elkies28.K28Q012.datum305.root
    22520 22521 22522
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum303 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum303 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum303 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum304 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum304 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum304 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum305 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum305 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum305 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22522, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137416) =
      [(22520, 2), (22521, 2), (22522, 2)])

/-- Fully split scalar CSR row 137417, above 255859. -/
theorem row_137417 : ordinaryPi (FullData.A.row (137417 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 255859) := ⟨Elkies28.K28Q012.datum306.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137417 : Fin 149155) 255859
    Elkies28.K28Q012.datum306.translatedRoot Elkies28.K28Q012.datum307.translatedRoot Elkies28.K28Q012.datum308.translatedRoot
    Elkies28.K28Q012.datum306.exponent Elkies28.K28Q012.datum307.exponent Elkies28.K28Q012.datum308.exponent
    Elkies28.K28Q012.datum306.root Elkies28.K28Q012.datum307.root Elkies28.K28Q012.datum308.root
    22523 22524 22525
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum306 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum306 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum306 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum307 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum307 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum307 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum308 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum308 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum308 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22525, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137417) =
      [(22523, 2), (22524, 2), (22525, 2)])

/-- Fully split scalar CSR row 137418, above 255877. -/
theorem row_137418 : ordinaryPi (FullData.A.row (137418 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 255877) := ⟨Elkies28.K28Q012.datum310.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137418 : Fin 149155) 255877
    Elkies28.K28Q012.datum310.translatedRoot Elkies28.K28Q012.datum311.translatedRoot Elkies28.K28Q012.datum312.translatedRoot
    Elkies28.K28Q012.datum310.exponent Elkies28.K28Q012.datum311.exponent Elkies28.K28Q012.datum312.exponent
    Elkies28.K28Q012.datum310.root Elkies28.K28Q012.datum311.root Elkies28.K28Q012.datum312.root
    22527 22528 22529
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum310 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum310 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum310 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum311 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum311 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum311 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum312 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum312 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum312 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22529, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137418) =
      [(22527, 2), (22528, 2), (22529, 2)])

/-- Fully split scalar CSR row 137419, above 255923. -/
theorem row_137419 : ordinaryPi (FullData.A.row (137419 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 255923) := ⟨Elkies28.K28Q012.datum316.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137419 : Fin 149155) 255923
    Elkies28.K28Q012.datum316.translatedRoot Elkies28.K28Q012.datum317.translatedRoot Elkies28.K28Q012.datum318.translatedRoot
    Elkies28.K28Q012.datum316.exponent Elkies28.K28Q012.datum317.exponent Elkies28.K28Q012.datum318.exponent
    Elkies28.K28Q012.datum316.root Elkies28.K28Q012.datum317.root Elkies28.K28Q012.datum318.root
    22533 22534 22535
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum316 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum316 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum316 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum317 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum317 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum317 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum318 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum318 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum318 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22535, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137419) =
      [(22533, 2), (22534, 2), (22535, 2)])

/-- Fully split scalar CSR row 137420, above 255947. -/
theorem row_137420 : ordinaryPi (FullData.A.row (137420 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 255947) := ⟨Elkies28.K28Q012.datum319.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137420 : Fin 149155) 255947
    Elkies28.K28Q012.datum319.translatedRoot Elkies28.K28Q012.datum320.translatedRoot Elkies28.K28Q012.datum321.translatedRoot
    Elkies28.K28Q012.datum319.exponent Elkies28.K28Q012.datum320.exponent Elkies28.K28Q012.datum321.exponent
    Elkies28.K28Q012.datum319.root Elkies28.K28Q012.datum320.root Elkies28.K28Q012.datum321.root
    22536 22537 22538
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum319 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum319 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum319 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum320 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum320 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum320 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum321 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum321 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum321 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22538, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137420) =
      [(22536, 2), (22537, 2), (22538, 2)])

/-- Fully split scalar CSR row 137421, above 255973. -/
theorem row_137421 : ordinaryPi (FullData.A.row (137421 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 255973) := ⟨Elkies28.K28Q012.datum322.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137421 : Fin 149155) 255973
    Elkies28.K28Q012.datum322.translatedRoot Elkies28.K28Q012.datum323.translatedRoot Elkies28.K28Q012.datum324.translatedRoot
    Elkies28.K28Q012.datum322.exponent Elkies28.K28Q012.datum323.exponent Elkies28.K28Q012.datum324.exponent
    Elkies28.K28Q012.datum322.root Elkies28.K28Q012.datum323.root Elkies28.K28Q012.datum324.root
    22539 22540 22541
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum322 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum322 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum322 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum323 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum323 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum323 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum324 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum324 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum324 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22541, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137421) =
      [(22539, 2), (22540, 2), (22541, 2)])

/-- Fully split scalar CSR row 137422, above 255989. -/
theorem row_137422 : ordinaryPi (FullData.A.row (137422 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 255989) := ⟨Elkies28.K28Q012.datum326.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137422 : Fin 149155) 255989
    Elkies28.K28Q012.datum326.translatedRoot Elkies28.K28Q012.datum327.translatedRoot Elkies28.K28Q012.datum328.translatedRoot
    Elkies28.K28Q012.datum326.exponent Elkies28.K28Q012.datum327.exponent Elkies28.K28Q012.datum328.exponent
    Elkies28.K28Q012.datum326.root Elkies28.K28Q012.datum327.root Elkies28.K28Q012.datum328.root
    22543 22544 22545
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum326 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum326 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum326 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum327 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum327 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum327 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum328 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum328 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum328 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22545, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137422) =
      [(22543, 2), (22544, 2), (22545, 2)])

/-- Fully split scalar CSR row 137423, above 256393. -/
theorem row_137423 : ordinaryPi (FullData.A.row (137423 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 256393) := ⟨Elkies28.K28Q012.datum350.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137423 : Fin 149155) 256393
    Elkies28.K28Q012.datum350.translatedRoot Elkies28.K28Q012.datum351.translatedRoot Elkies28.K28Q012.datum352.translatedRoot
    Elkies28.K28Q012.datum350.exponent Elkies28.K28Q012.datum351.exponent Elkies28.K28Q012.datum352.exponent
    Elkies28.K28Q012.datum350.root Elkies28.K28Q012.datum351.root Elkies28.K28Q012.datum352.root
    22567 22568 22569
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum350 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum350 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum350 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum351 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum351 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum351 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum352 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum352 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum352 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22569, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137423) =
      [(22567, 2), (22568, 2), (22569, 2)])

/-- Fully split scalar CSR row 137424, above 256471. -/
theorem row_137424 : ordinaryPi (FullData.A.row (137424 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 256471) := ⟨Elkies28.K28Q012.datum355.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137424 : Fin 149155) 256471
    Elkies28.K28Q012.datum355.translatedRoot Elkies28.K28Q012.datum356.translatedRoot Elkies28.K28Q012.datum357.translatedRoot
    Elkies28.K28Q012.datum355.exponent Elkies28.K28Q012.datum356.exponent Elkies28.K28Q012.datum357.exponent
    Elkies28.K28Q012.datum355.root Elkies28.K28Q012.datum356.root Elkies28.K28Q012.datum357.root
    22572 22573 22574
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum355 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum355 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum355 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum356 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum356 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum356 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum357 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum357 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum357 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22574, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137424) =
      [(22572, 2), (22573, 2), (22574, 2)])

/-- Fully split scalar CSR row 137425, above 256889. -/
theorem row_137425 : ordinaryPi (FullData.A.row (137425 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 256889) := ⟨Elkies28.K28Q012.datum375.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137425 : Fin 149155) 256889
    Elkies28.K28Q012.datum375.translatedRoot Elkies28.K28Q012.datum376.translatedRoot Elkies28.K28Q012.datum377.translatedRoot
    Elkies28.K28Q012.datum375.exponent Elkies28.K28Q012.datum376.exponent Elkies28.K28Q012.datum377.exponent
    Elkies28.K28Q012.datum375.root Elkies28.K28Q012.datum376.root Elkies28.K28Q012.datum377.root
    22592 22593 22594
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum375 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum375 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum375 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum376 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum376 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum376 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum377 ∈ Elkies28.K28C112.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum377 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum377 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22594, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137425) =
      [(22592, 2), (22593, 2), (22594, 2)])

/-- Fully split scalar CSR row 137426, above 257017. -/
theorem row_137426 : ordinaryPi (FullData.A.row (137426 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 257017) := ⟨Elkies28.K28Q012.datum383.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137426 : Fin 149155) 257017
    Elkies28.K28Q012.datum383.translatedRoot Elkies28.K28Q012.datum384.translatedRoot Elkies28.K28Q012.datum385.translatedRoot
    Elkies28.K28Q012.datum383.exponent Elkies28.K28Q012.datum384.exponent Elkies28.K28Q012.datum385.exponent
    Elkies28.K28Q012.datum383.root Elkies28.K28Q012.datum384.root Elkies28.K28Q012.datum385.root
    22600 22601 22602
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum383 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum383 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum383 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22600, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum384 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum384 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum384 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum385 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum385 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum385 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22602, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137426) =
      [(22600, 2), (22601, 2), (22602, 2)])

/-- Fully split scalar CSR row 137427, above 257053. -/
theorem row_137427 : ordinaryPi (FullData.A.row (137427 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 257053) := ⟨Elkies28.K28Q012.datum386.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137427 : Fin 149155) 257053
    Elkies28.K28Q012.datum386.translatedRoot Elkies28.K28Q012.datum387.translatedRoot Elkies28.K28Q012.datum388.translatedRoot
    Elkies28.K28Q012.datum386.exponent Elkies28.K28Q012.datum387.exponent Elkies28.K28Q012.datum388.exponent
    Elkies28.K28Q012.datum386.root Elkies28.K28Q012.datum387.root Elkies28.K28Q012.datum388.root
    22603 22604 22605
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum386 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum386 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum386 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum387 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum387 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum387 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum388 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum388 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum388 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22605, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137427) =
      [(22603, 2), (22604, 2), (22605, 2)])

/-- Fully split scalar CSR row 137428, above 257069. -/
theorem row_137428 : ordinaryPi (FullData.A.row (137428 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 257069) := ⟨Elkies28.K28Q012.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137428 : Fin 149155) 257069
    Elkies28.K28Q012.datum389.translatedRoot Elkies28.K28Q012.datum390.translatedRoot Elkies28.K28Q012.datum391.translatedRoot
    Elkies28.K28Q012.datum389.exponent Elkies28.K28Q012.datum390.exponent Elkies28.K28Q012.datum391.exponent
    Elkies28.K28Q012.datum389.root Elkies28.K28Q012.datum390.root Elkies28.K28Q012.datum391.root
    22606 22607 22608
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum389 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum389 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum389 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum390 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum390 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum390 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22607, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum391 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum391 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum391 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22608, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137428) =
      [(22606, 2), (22607, 2), (22608, 2)])

/-- Fully split scalar CSR row 137429, above 257107. -/
theorem row_137429 : ordinaryPi (FullData.A.row (137429 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 257107) := ⟨Elkies28.K28Q012.datum394.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137429 : Fin 149155) 257107
    Elkies28.K28Q012.datum394.translatedRoot Elkies28.K28Q012.datum395.translatedRoot Elkies28.K28Q012.datum396.translatedRoot
    Elkies28.K28Q012.datum394.exponent Elkies28.K28Q012.datum395.exponent Elkies28.K28Q012.datum396.exponent
    Elkies28.K28Q012.datum394.root Elkies28.K28Q012.datum395.root Elkies28.K28Q012.datum396.root
    22611 22612 22613
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum394 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum394 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum394 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22611, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum395 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum395 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum395 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22612, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum396 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum396 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum396 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22613, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137429) =
      [(22611, 2), (22612, 2), (22613, 2)])

/-- Fully split scalar CSR row 137430, above 257239. -/
theorem row_137430 : ordinaryPi (FullData.A.row (137430 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 257239) := ⟨Elkies28.K28Q013.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137430 : Fin 149155) 257239
    Elkies28.K28Q013.datum002.translatedRoot Elkies28.K28Q013.datum003.translatedRoot Elkies28.K28Q013.datum004.translatedRoot
    Elkies28.K28Q013.datum002.exponent Elkies28.K28Q013.datum003.exponent Elkies28.K28Q013.datum004.exponent
    Elkies28.K28Q013.datum002.root Elkies28.K28Q013.datum003.root Elkies28.K28Q013.datum004.root
    22619 22620 22621
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum002 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum002 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum002 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum003 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum003 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum003 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum004 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum004 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum004 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22621, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137430) =
      [(22619, 2), (22620, 2), (22621, 2)])

/-- Fully split scalar CSR row 137431, above 257351. -/
theorem row_137431 : ordinaryPi (FullData.A.row (137431 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 257351) := ⟨Elkies28.K28Q013.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137431 : Fin 149155) 257351
    Elkies28.K28Q013.datum011.translatedRoot Elkies28.K28Q013.datum012.translatedRoot Elkies28.K28Q013.datum013.translatedRoot
    Elkies28.K28Q013.datum011.exponent Elkies28.K28Q013.datum012.exponent Elkies28.K28Q013.datum013.exponent
    Elkies28.K28Q013.datum011.root Elkies28.K28Q013.datum012.root Elkies28.K28Q013.datum013.root
    22628 22629 22630
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum011 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum011 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum011 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum012 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum012 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum012 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum013 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum013 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum013 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22630, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137431) =
      [(22628, 2), (22629, 2), (22630, 2)])

/-- Fully split scalar CSR row 137432, above 257371. -/
theorem row_137432 : ordinaryPi (FullData.A.row (137432 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 257371) := ⟨Elkies28.K28Q013.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137432 : Fin 149155) 257371
    Elkies28.K28Q013.datum015.translatedRoot Elkies28.K28Q013.datum016.translatedRoot Elkies28.K28Q013.datum017.translatedRoot
    Elkies28.K28Q013.datum015.exponent Elkies28.K28Q013.datum016.exponent Elkies28.K28Q013.datum017.exponent
    Elkies28.K28Q013.datum015.root Elkies28.K28Q013.datum016.root Elkies28.K28Q013.datum017.root
    22632 22633 22634
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum015 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum015 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum015 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22632, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum016 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum016 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum016 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum017 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum017 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum017 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22634, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137432) =
      [(22632, 2), (22633, 2), (22634, 2)])

/-- Fully split scalar CSR row 137433, above 257399. -/
theorem row_137433 : ordinaryPi (FullData.A.row (137433 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 257399) := ⟨Elkies28.K28Q013.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137433 : Fin 149155) 257399
    Elkies28.K28Q013.datum018.translatedRoot Elkies28.K28Q013.datum019.translatedRoot Elkies28.K28Q013.datum020.translatedRoot
    Elkies28.K28Q013.datum018.exponent Elkies28.K28Q013.datum019.exponent Elkies28.K28Q013.datum020.exponent
    Elkies28.K28Q013.datum018.root Elkies28.K28Q013.datum019.root Elkies28.K28Q013.datum020.root
    22635 22636 22637
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum018 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum018 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum018 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum019 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum019 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum019 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum020 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum020 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum020 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22637, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137433) =
      [(22635, 2), (22636, 2), (22637, 2)])

/-- Fully split scalar CSR row 137434, above 257501. -/
theorem row_137434 : ordinaryPi (FullData.A.row (137434 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 257501) := ⟨Elkies28.K28Q013.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137434 : Fin 149155) 257501
    Elkies28.K28Q013.datum029.translatedRoot Elkies28.K28Q013.datum030.translatedRoot Elkies28.K28Q013.datum031.translatedRoot
    Elkies28.K28Q013.datum029.exponent Elkies28.K28Q013.datum030.exponent Elkies28.K28Q013.datum031.exponent
    Elkies28.K28Q013.datum029.root Elkies28.K28Q013.datum030.root Elkies28.K28Q013.datum031.root
    22646 22647 22648
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum029 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum029 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum029 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum030 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum030 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum030 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum031 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum031 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum031 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22648, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137434) =
      [(22646, 2), (22647, 2), (22648, 2)])

/-- Fully split scalar CSR row 137435, above 257503. -/
theorem row_137435 : ordinaryPi (FullData.A.row (137435 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 257503) := ⟨Elkies28.K28Q013.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137435 : Fin 149155) 257503
    Elkies28.K28Q013.datum032.translatedRoot Elkies28.K28Q013.datum033.translatedRoot Elkies28.K28Q013.datum034.translatedRoot
    Elkies28.K28Q013.datum032.exponent Elkies28.K28Q013.datum033.exponent Elkies28.K28Q013.datum034.exponent
    Elkies28.K28Q013.datum032.root Elkies28.K28Q013.datum033.root Elkies28.K28Q013.datum034.root
    22649 22650 22651
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum032 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum032 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum033 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum033 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum033 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum034 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum034 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum034 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22651, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137435) =
      [(22649, 2), (22650, 2), (22651, 2)])

/-- Fully split scalar CSR row 137436, above 257561. -/
theorem row_137436 : ordinaryPi (FullData.A.row (137436 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 257561) := ⟨Elkies28.K28Q013.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137436 : Fin 149155) 257561
    Elkies28.K28Q013.datum037.translatedRoot Elkies28.K28Q013.datum038.translatedRoot Elkies28.K28Q013.datum039.translatedRoot
    Elkies28.K28Q013.datum037.exponent Elkies28.K28Q013.datum038.exponent Elkies28.K28Q013.datum039.exponent
    Elkies28.K28Q013.datum037.root Elkies28.K28Q013.datum038.root Elkies28.K28Q013.datum039.root
    22654 22655 22656
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum037 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum037 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum037 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum038 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum038 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum038 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22655, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum039 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum039 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum039 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22656, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137436) =
      [(22654, 2), (22655, 2), (22656, 2)])

/-- Fully split scalar CSR row 137437, above 257711. -/
theorem row_137437 : ordinaryPi (FullData.A.row (137437 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 257711) := ⟨Elkies28.K28Q013.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137437 : Fin 149155) 257711
    Elkies28.K28Q013.datum046.translatedRoot Elkies28.K28Q013.datum047.translatedRoot Elkies28.K28Q013.datum048.translatedRoot
    Elkies28.K28Q013.datum046.exponent Elkies28.K28Q013.datum047.exponent Elkies28.K28Q013.datum048.exponent
    Elkies28.K28Q013.datum046.root Elkies28.K28Q013.datum047.root Elkies28.K28Q013.datum048.root
    22663 22664 22665
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum046 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum046 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum046 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum047 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum047 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum047 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum048 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum048 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum048 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22665, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137437) =
      [(22663, 2), (22664, 2), (22665, 2)])

/-- Fully split scalar CSR row 137438, above 257947. -/
theorem row_137438 : ordinaryPi (FullData.A.row (137438 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 257947) := ⟨Elkies28.K28Q013.datum060.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137438 : Fin 149155) 257947
    Elkies28.K28Q013.datum060.translatedRoot Elkies28.K28Q013.datum061.translatedRoot Elkies28.K28Q013.datum062.translatedRoot
    Elkies28.K28Q013.datum060.exponent Elkies28.K28Q013.datum061.exponent Elkies28.K28Q013.datum062.exponent
    Elkies28.K28Q013.datum060.root Elkies28.K28Q013.datum061.root Elkies28.K28Q013.datum062.root
    22677 22678 22679
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum060 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum060 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum060 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum061 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum061 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum061 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum062 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum062 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum062 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22679, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137438) =
      [(22677, 2), (22678, 2), (22679, 2)])

/-- Fully split scalar CSR row 137439, above 257993. -/
theorem row_137439 : ordinaryPi (FullData.A.row (137439 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 257993) := ⟨Elkies28.K28Q013.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137439 : Fin 149155) 257993
    Elkies28.K28Q013.datum064.translatedRoot Elkies28.K28Q013.datum065.translatedRoot Elkies28.K28Q013.datum066.translatedRoot
    Elkies28.K28Q013.datum064.exponent Elkies28.K28Q013.datum065.exponent Elkies28.K28Q013.datum066.exponent
    Elkies28.K28Q013.datum064.root Elkies28.K28Q013.datum065.root Elkies28.K28Q013.datum066.root
    22681 22682 22683
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum064 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum064 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum064 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum065 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum065 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum065 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22682, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum066 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum066 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum066 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22683, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137439) =
      [(22681, 2), (22682, 2), (22683, 2)])

/-- Fully split scalar CSR row 137440, above 258131. -/
theorem row_137440 : ordinaryPi (FullData.A.row (137440 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 258131) := ⟨Elkies28.K28Q013.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137440 : Fin 149155) 258131
    Elkies28.K28Q013.datum074.translatedRoot Elkies28.K28Q013.datum075.translatedRoot Elkies28.K28Q013.datum076.translatedRoot
    Elkies28.K28Q013.datum074.exponent Elkies28.K28Q013.datum075.exponent Elkies28.K28Q013.datum076.exponent
    Elkies28.K28Q013.datum074.root Elkies28.K28Q013.datum075.root Elkies28.K28Q013.datum076.root
    22691 22692 22693
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum074 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum074 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum074 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum075 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum075 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum075 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum076 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum076 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum076 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22693, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137440) =
      [(22691, 2), (22692, 2), (22693, 2)])

/-- Fully split scalar CSR row 137441, above 258241. -/
theorem row_137441 : ordinaryPi (FullData.A.row (137441 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 258241) := ⟨Elkies28.K28Q013.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137441 : Fin 149155) 258241
    Elkies28.K28Q013.datum079.translatedRoot Elkies28.K28Q013.datum080.translatedRoot Elkies28.K28Q013.datum081.translatedRoot
    Elkies28.K28Q013.datum079.exponent Elkies28.K28Q013.datum080.exponent Elkies28.K28Q013.datum081.exponent
    Elkies28.K28Q013.datum079.root Elkies28.K28Q013.datum080.root Elkies28.K28Q013.datum081.root
    22696 22697 22698
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum079 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum079 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum079 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum080 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum080 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum080 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum081 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum081 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum081 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22698, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137441) =
      [(22696, 2), (22697, 2), (22698, 2)])

/-- Fully split scalar CSR row 137442, above 258331. -/
theorem row_137442 : ordinaryPi (FullData.A.row (137442 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 258331) := ⟨Elkies28.K28Q013.datum086.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137442 : Fin 149155) 258331
    Elkies28.K28Q013.datum086.translatedRoot Elkies28.K28Q013.datum087.translatedRoot Elkies28.K28Q013.datum088.translatedRoot
    Elkies28.K28Q013.datum086.exponent Elkies28.K28Q013.datum087.exponent Elkies28.K28Q013.datum088.exponent
    Elkies28.K28Q013.datum086.root Elkies28.K28Q013.datum087.root Elkies28.K28Q013.datum088.root
    22703 22704 22705
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum086 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum086 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum086 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22703, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum087 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum087 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum087 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum088 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum088 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum088 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22705, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137442) =
      [(22703, 2), (22704, 2), (22705, 2)])

/-- Fully split scalar CSR row 137443, above 258407. -/
theorem row_137443 : ordinaryPi (FullData.A.row (137443 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 258407) := ⟨Elkies28.K28Q013.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137443 : Fin 149155) 258407
    Elkies28.K28Q013.datum092.translatedRoot Elkies28.K28Q013.datum093.translatedRoot Elkies28.K28Q013.datum094.translatedRoot
    Elkies28.K28Q013.datum092.exponent Elkies28.K28Q013.datum093.exponent Elkies28.K28Q013.datum094.exponent
    Elkies28.K28Q013.datum092.root Elkies28.K28Q013.datum093.root Elkies28.K28Q013.datum094.root
    22709 22710 22711
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum092 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum092 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum092 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum093 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum093 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum093 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum094 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum094 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum094 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22711, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137443) =
      [(22709, 2), (22710, 2), (22711, 2)])

/-- Fully split scalar CSR row 137444, above 258449. -/
theorem row_137444 : ordinaryPi (FullData.A.row (137444 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 258449) := ⟨Elkies28.K28Q013.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137444 : Fin 149155) 258449
    Elkies28.K28Q013.datum097.translatedRoot Elkies28.K28Q013.datum098.translatedRoot Elkies28.K28Q013.datum099.translatedRoot
    Elkies28.K28Q013.datum097.exponent Elkies28.K28Q013.datum098.exponent Elkies28.K28Q013.datum099.exponent
    Elkies28.K28Q013.datum097.root Elkies28.K28Q013.datum098.root Elkies28.K28Q013.datum099.root
    22714 22715 22716
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum097 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum097 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum097 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22714, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum098 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum098 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum098 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum099 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum099 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum099 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22716, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137444) =
      [(22714, 2), (22715, 2), (22716, 2)])

/-- Fully split scalar CSR row 137445, above 258521. -/
theorem row_137445 : ordinaryPi (FullData.A.row (137445 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 258521) := ⟨Elkies28.K28Q013.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137445 : Fin 149155) 258521
    Elkies28.K28Q013.datum101.translatedRoot Elkies28.K28Q013.datum102.translatedRoot Elkies28.K28Q013.datum103.translatedRoot
    Elkies28.K28Q013.datum101.exponent Elkies28.K28Q013.datum102.exponent Elkies28.K28Q013.datum103.exponent
    Elkies28.K28Q013.datum101.root Elkies28.K28Q013.datum102.root Elkies28.K28Q013.datum103.root
    22718 22719 22720
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum101 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum101 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum101 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum102 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum102 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum102 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum103 ∈ Elkies28.K28C113.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum103 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum103 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q013.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨22720, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137445) =
      [(22718, 2), (22719, 2), (22720, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
