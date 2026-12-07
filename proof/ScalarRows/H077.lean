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
/-- Fully split scalar CSR row 141346, above 562019. -/
theorem row_141346 : ordinaryPi (FullData.A.row (141346 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 562019) := ⟨Elkies28.K28Q071.datum300.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141346 : Fin 149155) 562019
    Elkies28.K28Q071.datum300.translatedRoot Elkies28.K28Q071.datum301.translatedRoot Elkies28.K28Q071.datum302.translatedRoot
    Elkies28.K28Q071.datum300.exponent Elkies28.K28Q071.datum301.exponent Elkies28.K28Q071.datum302.exponent
    Elkies28.K28Q071.datum300.root Elkies28.K28Q071.datum301.root Elkies28.K28Q071.datum302.root
    46117 46118 46119
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum300 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum300 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum300 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum301 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum301 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum301 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum302 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum302 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum302 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46119, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141346) =
      [(46117, 2), (46118, 2), (46119, 2)])

/-- Fully split scalar CSR row 141347, above 562091. -/
theorem row_141347 : ordinaryPi (FullData.A.row (141347 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 562091) := ⟨Elkies28.K28Q071.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141347 : Fin 149155) 562091
    Elkies28.K28Q071.datum304.translatedRoot Elkies28.K28Q071.datum305.translatedRoot Elkies28.K28Q071.datum306.translatedRoot
    Elkies28.K28Q071.datum304.exponent Elkies28.K28Q071.datum305.exponent Elkies28.K28Q071.datum306.exponent
    Elkies28.K28Q071.datum304.root Elkies28.K28Q071.datum305.root Elkies28.K28Q071.datum306.root
    46121 46122 46123
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum304 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum304 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum304 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum305 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum305 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum305 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum306 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum306 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum306 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46123, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141347) =
      [(46121, 2), (46122, 2), (46123, 2)])

/-- Fully split scalar CSR row 141348, above 562147. -/
theorem row_141348 : ordinaryPi (FullData.A.row (141348 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 562147) := ⟨Elkies28.K28Q071.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141348 : Fin 149155) 562147
    Elkies28.K28Q071.datum307.translatedRoot Elkies28.K28Q071.datum308.translatedRoot Elkies28.K28Q071.datum309.translatedRoot
    Elkies28.K28Q071.datum307.exponent Elkies28.K28Q071.datum308.exponent Elkies28.K28Q071.datum309.exponent
    Elkies28.K28Q071.datum307.root Elkies28.K28Q071.datum308.root Elkies28.K28Q071.datum309.root
    46124 46125 46126
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum307 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum307 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum307 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum308 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum308 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum308 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum309 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum309 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum309 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46126, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141348) =
      [(46124, 2), (46125, 2), (46126, 2)])

/-- Fully split scalar CSR row 141349, above 562181. -/
theorem row_141349 : ordinaryPi (FullData.A.row (141349 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 562181) := ⟨Elkies28.K28Q071.datum310.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141349 : Fin 149155) 562181
    Elkies28.K28Q071.datum310.translatedRoot Elkies28.K28Q071.datum311.translatedRoot Elkies28.K28Q071.datum312.translatedRoot
    Elkies28.K28Q071.datum310.exponent Elkies28.K28Q071.datum311.exponent Elkies28.K28Q071.datum312.exponent
    Elkies28.K28Q071.datum310.root Elkies28.K28Q071.datum311.root Elkies28.K28Q071.datum312.root
    46127 46128 46129
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum310 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum310 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum310 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum311 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum311 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum311 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum312 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum312 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum312 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46129, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141349) =
      [(46127, 2), (46128, 2), (46129, 2)])

/-- Fully split scalar CSR row 141350, above 562201. -/
theorem row_141350 : ordinaryPi (FullData.A.row (141350 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 562201) := ⟨Elkies28.K28Q071.datum314.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141350 : Fin 149155) 562201
    Elkies28.K28Q071.datum314.translatedRoot Elkies28.K28Q071.datum315.translatedRoot Elkies28.K28Q071.datum316.translatedRoot
    Elkies28.K28Q071.datum314.exponent Elkies28.K28Q071.datum315.exponent Elkies28.K28Q071.datum316.exponent
    Elkies28.K28Q071.datum314.root Elkies28.K28Q071.datum315.root Elkies28.K28Q071.datum316.root
    46131 46132 46133
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum314 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum314 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum314 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum315 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum315 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum315 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum316 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum316 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum316 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46133, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141350) =
      [(46131, 2), (46132, 2), (46133, 2)])

/-- Fully split scalar CSR row 141351, above 562259. -/
theorem row_141351 : ordinaryPi (FullData.A.row (141351 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 562259) := ⟨Elkies28.K28Q071.datum318.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141351 : Fin 149155) 562259
    Elkies28.K28Q071.datum318.translatedRoot Elkies28.K28Q071.datum319.translatedRoot Elkies28.K28Q071.datum320.translatedRoot
    Elkies28.K28Q071.datum318.exponent Elkies28.K28Q071.datum319.exponent Elkies28.K28Q071.datum320.exponent
    Elkies28.K28Q071.datum318.root Elkies28.K28Q071.datum319.root Elkies28.K28Q071.datum320.root
    46135 46136 46137
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum318 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum318 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum318 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum319 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum319 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum319 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum320 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum320 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum320 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46137, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141351) =
      [(46135, 2), (46136, 2), (46137, 2)])

/-- Fully split scalar CSR row 141352, above 562351. -/
theorem row_141352 : ordinaryPi (FullData.A.row (141352 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 562351) := ⟨Elkies28.K28Q071.datum328.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141352 : Fin 149155) 562351
    Elkies28.K28Q071.datum328.translatedRoot Elkies28.K28Q071.datum329.translatedRoot Elkies28.K28Q071.datum330.translatedRoot
    Elkies28.K28Q071.datum328.exponent Elkies28.K28Q071.datum329.exponent Elkies28.K28Q071.datum330.exponent
    Elkies28.K28Q071.datum328.root Elkies28.K28Q071.datum329.root Elkies28.K28Q071.datum330.root
    46145 46146 46147
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum328 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum328 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum328 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum329 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum329 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum329 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum330 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum330 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum330 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46147, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141352) =
      [(46145, 2), (46146, 2), (46147, 2)])

/-- Fully split scalar CSR row 141353, above 562477. -/
theorem row_141353 : ordinaryPi (FullData.A.row (141353 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 562477) := ⟨Elkies28.K28Q071.datum339.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141353 : Fin 149155) 562477
    Elkies28.K28Q071.datum339.translatedRoot Elkies28.K28Q071.datum340.translatedRoot Elkies28.K28Q071.datum341.translatedRoot
    Elkies28.K28Q071.datum339.exponent Elkies28.K28Q071.datum340.exponent Elkies28.K28Q071.datum341.exponent
    Elkies28.K28Q071.datum339.root Elkies28.K28Q071.datum340.root Elkies28.K28Q071.datum341.root
    46156 46157 46158
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum339 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum339 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum339 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46156, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum340 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum340 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum340 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum341 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum341 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum341 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46158, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141353) =
      [(46156, 2), (46157, 2), (46158, 2)])

/-- Fully split scalar CSR row 141354, above 562517. -/
theorem row_141354 : ordinaryPi (FullData.A.row (141354 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 562517) := ⟨Elkies28.K28Q071.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141354 : Fin 149155) 562517
    Elkies28.K28Q071.datum343.translatedRoot Elkies28.K28Q071.datum344.translatedRoot Elkies28.K28Q071.datum345.translatedRoot
    Elkies28.K28Q071.datum343.exponent Elkies28.K28Q071.datum344.exponent Elkies28.K28Q071.datum345.exponent
    Elkies28.K28Q071.datum343.root Elkies28.K28Q071.datum344.root Elkies28.K28Q071.datum345.root
    46160 46161 46162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum343 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum343 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum343 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum344 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum344 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum344 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum345 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum345 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum345 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141354) =
      [(46160, 2), (46161, 2), (46162, 2)])

/-- Fully split scalar CSR row 141355, above 562669. -/
theorem row_141355 : ordinaryPi (FullData.A.row (141355 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 562669) := ⟨Elkies28.K28Q071.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141355 : Fin 149155) 562669
    Elkies28.K28Q071.datum356.translatedRoot Elkies28.K28Q071.datum357.translatedRoot Elkies28.K28Q071.datum358.translatedRoot
    Elkies28.K28Q071.datum356.exponent Elkies28.K28Q071.datum357.exponent Elkies28.K28Q071.datum358.exponent
    Elkies28.K28Q071.datum356.root Elkies28.K28Q071.datum357.root Elkies28.K28Q071.datum358.root
    46173 46174 46175
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum356 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum356 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum356 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum357 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum357 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum357 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum358 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum358 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum358 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46175, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141355) =
      [(46173, 2), (46174, 2), (46175, 2)])

/-- Fully split scalar CSR row 141356, above 562789. -/
theorem row_141356 : ordinaryPi (FullData.A.row (141356 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 562789) := ⟨Elkies28.K28Q071.datum369.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141356 : Fin 149155) 562789
    Elkies28.K28Q071.datum369.translatedRoot Elkies28.K28Q071.datum370.translatedRoot Elkies28.K28Q071.datum371.translatedRoot
    Elkies28.K28Q071.datum369.exponent Elkies28.K28Q071.datum370.exponent Elkies28.K28Q071.datum371.exponent
    Elkies28.K28Q071.datum369.root Elkies28.K28Q071.datum370.root Elkies28.K28Q071.datum371.root
    46186 46187 46188
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum369 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum369 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum369 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum370 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum370 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum370 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum371 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum371 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum371 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46188, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141356) =
      [(46186, 2), (46187, 2), (46188, 2)])

/-- Fully split scalar CSR row 141357, above 562901. -/
theorem row_141357 : ordinaryPi (FullData.A.row (141357 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 562901) := ⟨Elkies28.K28Q071.datum373.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141357 : Fin 149155) 562901
    Elkies28.K28Q071.datum373.translatedRoot Elkies28.K28Q071.datum374.translatedRoot Elkies28.K28Q071.datum375.translatedRoot
    Elkies28.K28Q071.datum373.exponent Elkies28.K28Q071.datum374.exponent Elkies28.K28Q071.datum375.exponent
    Elkies28.K28Q071.datum373.root Elkies28.K28Q071.datum374.root Elkies28.K28Q071.datum375.root
    46190 46191 46192
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum373 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum373 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum373 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum374 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum374 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum374 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum375 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum375 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum375 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46192, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141357) =
      [(46190, 2), (46191, 2), (46192, 2)])

/-- Fully split scalar CSR row 141358, above 562949. -/
theorem row_141358 : ordinaryPi (FullData.A.row (141358 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 562949) := ⟨Elkies28.K28Q071.datum377.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141358 : Fin 149155) 562949
    Elkies28.K28Q071.datum377.translatedRoot Elkies28.K28Q071.datum378.translatedRoot Elkies28.K28Q071.datum379.translatedRoot
    Elkies28.K28Q071.datum377.exponent Elkies28.K28Q071.datum378.exponent Elkies28.K28Q071.datum379.exponent
    Elkies28.K28Q071.datum377.root Elkies28.K28Q071.datum378.root Elkies28.K28Q071.datum379.root
    46194 46195 46196
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum377 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum377 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum377 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum378 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum378 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum378 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum379 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum379 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum379 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46196, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141358) =
      [(46194, 2), (46195, 2), (46196, 2)])

/-- Fully split scalar CSR row 141359, above 562979. -/
theorem row_141359 : ordinaryPi (FullData.A.row (141359 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 562979) := ⟨Elkies28.K28Q071.datum382.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141359 : Fin 149155) 562979
    Elkies28.K28Q071.datum382.translatedRoot Elkies28.K28Q071.datum383.translatedRoot Elkies28.K28Q071.datum384.translatedRoot
    Elkies28.K28Q071.datum382.exponent Elkies28.K28Q071.datum383.exponent Elkies28.K28Q071.datum384.exponent
    Elkies28.K28Q071.datum382.root Elkies28.K28Q071.datum383.root Elkies28.K28Q071.datum384.root
    46199 46200 46201
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum382 ∈ Elkies28.K28C230.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum382 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum382 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum383 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum383 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum383 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46200, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum384 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum384 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum384 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46201, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141359) =
      [(46199, 2), (46200, 2), (46201, 2)])

/-- Fully split scalar CSR row 141360, above 563009. -/
theorem row_141360 : ordinaryPi (FullData.A.row (141360 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 563009) := ⟨Elkies28.K28Q071.datum386.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141360 : Fin 149155) 563009
    Elkies28.K28Q071.datum386.translatedRoot Elkies28.K28Q071.datum387.translatedRoot Elkies28.K28Q071.datum388.translatedRoot
    Elkies28.K28Q071.datum386.exponent Elkies28.K28Q071.datum387.exponent Elkies28.K28Q071.datum388.exponent
    Elkies28.K28Q071.datum386.root Elkies28.K28Q071.datum387.root Elkies28.K28Q071.datum388.root
    46203 46204 46205
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum386 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum386 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum386 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum387 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum387 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum387 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46204, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum388 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum388 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum388 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46205, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141360) =
      [(46203, 2), (46204, 2), (46205, 2)])

/-- Fully split scalar CSR row 141361, above 563113. -/
theorem row_141361 : ordinaryPi (FullData.A.row (141361 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 563113) := ⟨Elkies28.K28Q071.datum395.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141361 : Fin 149155) 563113
    Elkies28.K28Q071.datum395.translatedRoot Elkies28.K28Q071.datum396.translatedRoot Elkies28.K28Q071.datum397.translatedRoot
    Elkies28.K28Q071.datum395.exponent Elkies28.K28Q071.datum396.exponent Elkies28.K28Q071.datum397.exponent
    Elkies28.K28Q071.datum395.root Elkies28.K28Q071.datum396.root Elkies28.K28Q071.datum397.root
    46212 46213 46214
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum395 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum395 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum395 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46212, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum396 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum396 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum396 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum397 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum397 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum397 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46214, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141361) =
      [(46212, 2), (46213, 2), (46214, 2)])

/-- Fully split scalar CSR row 141362, above 563131. -/
theorem row_141362 : ordinaryPi (FullData.A.row (141362 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 563131) := ⟨Elkies28.K28Q071.datum398.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141362 : Fin 149155) 563131
    Elkies28.K28Q071.datum398.translatedRoot Elkies28.K28Q071.datum399.translatedRoot Elkies28.K28Q072.datum000.translatedRoot
    Elkies28.K28Q071.datum398.exponent Elkies28.K28Q071.datum399.exponent Elkies28.K28Q072.datum000.exponent
    Elkies28.K28Q071.datum398.root Elkies28.K28Q071.datum399.root Elkies28.K28Q072.datum000.root
    46215 46216 46217
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum398 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum398 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum398 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46215, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum399 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum399 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum399 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum000 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum000 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum000 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46217, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141362) =
      [(46215, 2), (46216, 2), (46217, 2)])

/-- Fully split scalar CSR row 141363, above 563411. -/
theorem row_141363 : ordinaryPi (FullData.A.row (141363 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 563411) := ⟨Elkies28.K28Q072.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141363 : Fin 149155) 563411
    Elkies28.K28Q072.datum009.translatedRoot Elkies28.K28Q072.datum010.translatedRoot Elkies28.K28Q072.datum011.translatedRoot
    Elkies28.K28Q072.datum009.exponent Elkies28.K28Q072.datum010.exponent Elkies28.K28Q072.datum011.exponent
    Elkies28.K28Q072.datum009.root Elkies28.K28Q072.datum010.root Elkies28.K28Q072.datum011.root
    46226 46227 46228
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum009 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum009 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum009 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum010 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum010 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum010 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum011 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum011 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum011 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46228, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141363) =
      [(46226, 2), (46227, 2), (46228, 2)])

/-- Fully split scalar CSR row 141364, above 563543. -/
theorem row_141364 : ordinaryPi (FullData.A.row (141364 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 563543) := ⟨Elkies28.K28Q072.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141364 : Fin 149155) 563543
    Elkies28.K28Q072.datum016.translatedRoot Elkies28.K28Q072.datum017.translatedRoot Elkies28.K28Q072.datum018.translatedRoot
    Elkies28.K28Q072.datum016.exponent Elkies28.K28Q072.datum017.exponent Elkies28.K28Q072.datum018.exponent
    Elkies28.K28Q072.datum016.root Elkies28.K28Q072.datum017.root Elkies28.K28Q072.datum018.root
    46233 46234 46235
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum016 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum016 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum016 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum017 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum017 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum017 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum018 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum018 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum018 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46235, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141364) =
      [(46233, 2), (46234, 2), (46235, 2)])

/-- Fully split scalar CSR row 141365, above 563551. -/
theorem row_141365 : ordinaryPi (FullData.A.row (141365 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 563551) := ⟨Elkies28.K28Q072.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141365 : Fin 149155) 563551
    Elkies28.K28Q072.datum019.translatedRoot Elkies28.K28Q072.datum020.translatedRoot Elkies28.K28Q072.datum021.translatedRoot
    Elkies28.K28Q072.datum019.exponent Elkies28.K28Q072.datum020.exponent Elkies28.K28Q072.datum021.exponent
    Elkies28.K28Q072.datum019.root Elkies28.K28Q072.datum020.root Elkies28.K28Q072.datum021.root
    46236 46237 46238
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum019 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum019 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum019 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46236, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum020 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum020 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum020 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum021 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum021 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum021 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46238, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141365) =
      [(46236, 2), (46237, 2), (46238, 2)])

/-- Fully split scalar CSR row 141366, above 563657. -/
theorem row_141366 : ordinaryPi (FullData.A.row (141366 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 563657) := ⟨Elkies28.K28Q072.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141366 : Fin 149155) 563657
    Elkies28.K28Q072.datum026.translatedRoot Elkies28.K28Q072.datum027.translatedRoot Elkies28.K28Q072.datum028.translatedRoot
    Elkies28.K28Q072.datum026.exponent Elkies28.K28Q072.datum027.exponent Elkies28.K28Q072.datum028.exponent
    Elkies28.K28Q072.datum026.root Elkies28.K28Q072.datum027.root Elkies28.K28Q072.datum028.root
    46243 46244 46245
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum026 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum026 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum026 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum027 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum027 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum027 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum028 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum028 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum028 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46245, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141366) =
      [(46243, 2), (46244, 2), (46245, 2)])

/-- Fully split scalar CSR row 141367, above 563999. -/
theorem row_141367 : ordinaryPi (FullData.A.row (141367 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 563999) := ⟨Elkies28.K28Q072.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141367 : Fin 149155) 563999
    Elkies28.K28Q072.datum046.translatedRoot Elkies28.K28Q072.datum047.translatedRoot Elkies28.K28Q072.datum048.translatedRoot
    Elkies28.K28Q072.datum046.exponent Elkies28.K28Q072.datum047.exponent Elkies28.K28Q072.datum048.exponent
    Elkies28.K28Q072.datum046.root Elkies28.K28Q072.datum047.root Elkies28.K28Q072.datum048.root
    46263 46264 46265
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum046 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum046 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum046 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum047 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum047 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum047 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum048 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum048 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum048 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46265, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141367) =
      [(46263, 2), (46264, 2), (46265, 2)])

/-- Fully split scalar CSR row 141368, above 564013. -/
theorem row_141368 : ordinaryPi (FullData.A.row (141368 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 564013) := ⟨Elkies28.K28Q072.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141368 : Fin 149155) 564013
    Elkies28.K28Q072.datum049.translatedRoot Elkies28.K28Q072.datum050.translatedRoot Elkies28.K28Q072.datum051.translatedRoot
    Elkies28.K28Q072.datum049.exponent Elkies28.K28Q072.datum050.exponent Elkies28.K28Q072.datum051.exponent
    Elkies28.K28Q072.datum049.root Elkies28.K28Q072.datum050.root Elkies28.K28Q072.datum051.root
    46266 46267 46268
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum049 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum049 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum049 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46266, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum050 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum050 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum050 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum051 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum051 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum051 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46268, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141368) =
      [(46266, 2), (46267, 2), (46268, 2)])

/-- Fully split scalar CSR row 141369, above 564133. -/
theorem row_141369 : ordinaryPi (FullData.A.row (141369 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 564133) := ⟨Elkies28.K28Q072.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141369 : Fin 149155) 564133
    Elkies28.K28Q072.datum055.translatedRoot Elkies28.K28Q072.datum056.translatedRoot Elkies28.K28Q072.datum057.translatedRoot
    Elkies28.K28Q072.datum055.exponent Elkies28.K28Q072.datum056.exponent Elkies28.K28Q072.datum057.exponent
    Elkies28.K28Q072.datum055.root Elkies28.K28Q072.datum056.root Elkies28.K28Q072.datum057.root
    46272 46273 46274
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum055 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum055 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum055 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum056 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum056 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum056 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum057 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum057 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum057 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46274, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141369) =
      [(46272, 2), (46273, 2), (46274, 2)])

/-- Fully split scalar CSR row 141370, above 564229. -/
theorem row_141370 : ordinaryPi (FullData.A.row (141370 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 564229) := ⟨Elkies28.K28Q072.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141370 : Fin 149155) 564229
    Elkies28.K28Q072.datum062.translatedRoot Elkies28.K28Q072.datum063.translatedRoot Elkies28.K28Q072.datum064.translatedRoot
    Elkies28.K28Q072.datum062.exponent Elkies28.K28Q072.datum063.exponent Elkies28.K28Q072.datum064.exponent
    Elkies28.K28Q072.datum062.root Elkies28.K28Q072.datum063.root Elkies28.K28Q072.datum064.root
    46279 46280 46281
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum062 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum062 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum062 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46279, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum063 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum063 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum063 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46280, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum064 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum064 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum064 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46281, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141370) =
      [(46279, 2), (46280, 2), (46281, 2)])

/-- Fully split scalar CSR row 141371, above 564233. -/
theorem row_141371 : ordinaryPi (FullData.A.row (141371 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 564233) := ⟨Elkies28.K28Q072.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141371 : Fin 149155) 564233
    Elkies28.K28Q072.datum065.translatedRoot Elkies28.K28Q072.datum066.translatedRoot Elkies28.K28Q072.datum067.translatedRoot
    Elkies28.K28Q072.datum065.exponent Elkies28.K28Q072.datum066.exponent Elkies28.K28Q072.datum067.exponent
    Elkies28.K28Q072.datum065.root Elkies28.K28Q072.datum066.root Elkies28.K28Q072.datum067.root
    46282 46283 46284
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum065 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum065 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum065 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum066 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum066 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum066 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum067 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum067 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum067 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46284, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141371) =
      [(46282, 2), (46283, 2), (46284, 2)])

/-- Fully split scalar CSR row 141372, above 564371. -/
theorem row_141372 : ordinaryPi (FullData.A.row (141372 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 564371) := ⟨Elkies28.K28Q072.datum073.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141372 : Fin 149155) 564371
    Elkies28.K28Q072.datum073.translatedRoot Elkies28.K28Q072.datum074.translatedRoot Elkies28.K28Q072.datum075.translatedRoot
    Elkies28.K28Q072.datum073.exponent Elkies28.K28Q072.datum074.exponent Elkies28.K28Q072.datum075.exponent
    Elkies28.K28Q072.datum073.root Elkies28.K28Q072.datum074.root Elkies28.K28Q072.datum075.root
    46290 46291 46292
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum073 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum073 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum073 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum074 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum074 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum074 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46291, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum075 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum075 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum075 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46292, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141372) =
      [(46290, 2), (46291, 2), (46292, 2)])

/-- Fully split scalar CSR row 141373, above 564373. -/
theorem row_141373 : ordinaryPi (FullData.A.row (141373 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 564373) := ⟨Elkies28.K28Q072.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141373 : Fin 149155) 564373
    Elkies28.K28Q072.datum076.translatedRoot Elkies28.K28Q072.datum077.translatedRoot Elkies28.K28Q072.datum078.translatedRoot
    Elkies28.K28Q072.datum076.exponent Elkies28.K28Q072.datum077.exponent Elkies28.K28Q072.datum078.exponent
    Elkies28.K28Q072.datum076.root Elkies28.K28Q072.datum077.root Elkies28.K28Q072.datum078.root
    46293 46294 46295
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum076 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum076 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum076 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum077 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum077 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum077 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum078 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum078 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum078 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46295, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141373) =
      [(46293, 2), (46294, 2), (46295, 2)])

/-- Fully split scalar CSR row 141374, above 564407. -/
theorem row_141374 : ordinaryPi (FullData.A.row (141374 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 564407) := ⟨Elkies28.K28Q072.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141374 : Fin 149155) 564407
    Elkies28.K28Q072.datum081.translatedRoot Elkies28.K28Q072.datum082.translatedRoot Elkies28.K28Q072.datum083.translatedRoot
    Elkies28.K28Q072.datum081.exponent Elkies28.K28Q072.datum082.exponent Elkies28.K28Q072.datum083.exponent
    Elkies28.K28Q072.datum081.root Elkies28.K28Q072.datum082.root Elkies28.K28Q072.datum083.root
    46298 46299 46300
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum081 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum081 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum081 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum082 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum082 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum082 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46299, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum083 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum083 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum083 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46300, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141374) =
      [(46298, 2), (46299, 2), (46300, 2)])

/-- Fully split scalar CSR row 141375, above 564593. -/
theorem row_141375 : ordinaryPi (FullData.A.row (141375 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 564593) := ⟨Elkies28.K28Q072.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141375 : Fin 149155) 564593
    Elkies28.K28Q072.datum091.translatedRoot Elkies28.K28Q072.datum092.translatedRoot Elkies28.K28Q072.datum093.translatedRoot
    Elkies28.K28Q072.datum091.exponent Elkies28.K28Q072.datum092.exponent Elkies28.K28Q072.datum093.exponent
    Elkies28.K28Q072.datum091.root Elkies28.K28Q072.datum092.root Elkies28.K28Q072.datum093.root
    46308 46309 46310
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum091 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum091 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum091 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum092 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum092 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum092 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum093 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum093 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum093 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46310, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141375) =
      [(46308, 2), (46309, 2), (46310, 2)])

/-- Fully split scalar CSR row 141376, above 564679. -/
theorem row_141376 : ordinaryPi (FullData.A.row (141376 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 564679) := ⟨Elkies28.K28Q072.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141376 : Fin 149155) 564679
    Elkies28.K28Q072.datum098.translatedRoot Elkies28.K28Q072.datum099.translatedRoot Elkies28.K28Q072.datum100.translatedRoot
    Elkies28.K28Q072.datum098.exponent Elkies28.K28Q072.datum099.exponent Elkies28.K28Q072.datum100.exponent
    Elkies28.K28Q072.datum098.root Elkies28.K28Q072.datum099.root Elkies28.K28Q072.datum100.root
    46315 46316 46317
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum098 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum098 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum098 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum099 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum099 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum099 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum100 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum100 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum100 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46317, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141376) =
      [(46315, 2), (46316, 2), (46317, 2)])

/-- Fully split scalar CSR row 141377, above 564709. -/
theorem row_141377 : ordinaryPi (FullData.A.row (141377 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 564709) := ⟨Elkies28.K28Q072.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141377 : Fin 149155) 564709
    Elkies28.K28Q072.datum101.translatedRoot Elkies28.K28Q072.datum102.translatedRoot Elkies28.K28Q072.datum103.translatedRoot
    Elkies28.K28Q072.datum101.exponent Elkies28.K28Q072.datum102.exponent Elkies28.K28Q072.datum103.exponent
    Elkies28.K28Q072.datum101.root Elkies28.K28Q072.datum102.root Elkies28.K28Q072.datum103.root
    46318 46319 46320
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum101 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum101 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum101 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum102 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum102 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum102 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum103 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum103 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum103 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46320, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141377) =
      [(46318, 2), (46319, 2), (46320, 2)])

/-- Fully split scalar CSR row 141378, above 564871. -/
theorem row_141378 : ordinaryPi (FullData.A.row (141378 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 564871) := ⟨Elkies28.K28Q072.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141378 : Fin 149155) 564871
    Elkies28.K28Q072.datum106.translatedRoot Elkies28.K28Q072.datum107.translatedRoot Elkies28.K28Q072.datum108.translatedRoot
    Elkies28.K28Q072.datum106.exponent Elkies28.K28Q072.datum107.exponent Elkies28.K28Q072.datum108.exponent
    Elkies28.K28Q072.datum106.root Elkies28.K28Q072.datum107.root Elkies28.K28Q072.datum108.root
    46323 46324 46325
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum106 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum106 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum106 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46323, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum107 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum107 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum107 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46324, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum108 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum108 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum108 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46325, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141378) =
      [(46323, 2), (46324, 2), (46325, 2)])

/-- Fully split scalar CSR row 141379, above 564917. -/
theorem row_141379 : ordinaryPi (FullData.A.row (141379 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 564917) := ⟨Elkies28.K28Q072.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141379 : Fin 149155) 564917
    Elkies28.K28Q072.datum110.translatedRoot Elkies28.K28Q072.datum111.translatedRoot Elkies28.K28Q072.datum112.translatedRoot
    Elkies28.K28Q072.datum110.exponent Elkies28.K28Q072.datum111.exponent Elkies28.K28Q072.datum112.exponent
    Elkies28.K28Q072.datum110.root Elkies28.K28Q072.datum111.root Elkies28.K28Q072.datum112.root
    46327 46328 46329
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum110 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum110 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum110 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum111 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum111 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum111 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum112 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum112 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum112 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46329, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141379) =
      [(46327, 2), (46328, 2), (46329, 2)])

/-- Fully split scalar CSR row 141380, above 564997. -/
theorem row_141380 : ordinaryPi (FullData.A.row (141380 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 564997) := ⟨Elkies28.K28Q072.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141380 : Fin 149155) 564997
    Elkies28.K28Q072.datum120.translatedRoot Elkies28.K28Q072.datum121.translatedRoot Elkies28.K28Q072.datum122.translatedRoot
    Elkies28.K28Q072.datum120.exponent Elkies28.K28Q072.datum121.exponent Elkies28.K28Q072.datum122.exponent
    Elkies28.K28Q072.datum120.root Elkies28.K28Q072.datum121.root Elkies28.K28Q072.datum122.root
    46337 46338 46339
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum120 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum120 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum120 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46337, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum121 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum121 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum121 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum122 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum122 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum122 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46339, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141380) =
      [(46337, 2), (46338, 2), (46339, 2)])

/-- Fully split scalar CSR row 141381, above 565057. -/
theorem row_141381 : ordinaryPi (FullData.A.row (141381 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 565057) := ⟨Elkies28.K28Q072.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141381 : Fin 149155) 565057
    Elkies28.K28Q072.datum125.translatedRoot Elkies28.K28Q072.datum126.translatedRoot Elkies28.K28Q072.datum127.translatedRoot
    Elkies28.K28Q072.datum125.exponent Elkies28.K28Q072.datum126.exponent Elkies28.K28Q072.datum127.exponent
    Elkies28.K28Q072.datum125.root Elkies28.K28Q072.datum126.root Elkies28.K28Q072.datum127.root
    46342 46343 46344
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum125 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum125 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum125 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum126 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum126 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum126 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum127 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum127 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum127 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46344, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141381) =
      [(46342, 2), (46343, 2), (46344, 2)])

/-- Fully split scalar CSR row 141382, above 565163. -/
theorem row_141382 : ordinaryPi (FullData.A.row (141382 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 565163) := ⟨Elkies28.K28Q072.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141382 : Fin 149155) 565163
    Elkies28.K28Q072.datum130.translatedRoot Elkies28.K28Q072.datum131.translatedRoot Elkies28.K28Q072.datum132.translatedRoot
    Elkies28.K28Q072.datum130.exponent Elkies28.K28Q072.datum131.exponent Elkies28.K28Q072.datum132.exponent
    Elkies28.K28Q072.datum130.root Elkies28.K28Q072.datum131.root Elkies28.K28Q072.datum132.root
    46347 46348 46349
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum130 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum130 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum130 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum131 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum131 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum131 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum132 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum132 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum132 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46349, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141382) =
      [(46347, 2), (46348, 2), (46349, 2)])

/-- Fully split scalar CSR row 141383, above 565171. -/
theorem row_141383 : ordinaryPi (FullData.A.row (141383 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 565171) := ⟨Elkies28.K28Q072.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141383 : Fin 149155) 565171
    Elkies28.K28Q072.datum133.translatedRoot Elkies28.K28Q072.datum134.translatedRoot Elkies28.K28Q072.datum135.translatedRoot
    Elkies28.K28Q072.datum133.exponent Elkies28.K28Q072.datum134.exponent Elkies28.K28Q072.datum135.exponent
    Elkies28.K28Q072.datum133.root Elkies28.K28Q072.datum134.root Elkies28.K28Q072.datum135.root
    46350 46351 46352
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum133 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum133 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum133 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum134 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum134 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum134 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum135 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum135 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum135 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46352, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141383) =
      [(46350, 2), (46351, 2), (46352, 2)])

/-- Fully split scalar CSR row 141384, above 565259. -/
theorem row_141384 : ordinaryPi (FullData.A.row (141384 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 565259) := ⟨Elkies28.K28Q072.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141384 : Fin 149155) 565259
    Elkies28.K28Q072.datum139.translatedRoot Elkies28.K28Q072.datum140.translatedRoot Elkies28.K28Q072.datum141.translatedRoot
    Elkies28.K28Q072.datum139.exponent Elkies28.K28Q072.datum140.exponent Elkies28.K28Q072.datum141.exponent
    Elkies28.K28Q072.datum139.root Elkies28.K28Q072.datum140.root Elkies28.K28Q072.datum141.root
    46356 46357 46358
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum139 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum139 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum139 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum140 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum140 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum140 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum141 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum141 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum141 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46358, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141384) =
      [(46356, 2), (46357, 2), (46358, 2)])

/-- Fully split scalar CSR row 141385, above 565589. -/
theorem row_141385 : ordinaryPi (FullData.A.row (141385 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 565589) := ⟨Elkies28.K28Q072.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141385 : Fin 149155) 565589
    Elkies28.K28Q072.datum158.translatedRoot Elkies28.K28Q072.datum159.translatedRoot Elkies28.K28Q072.datum160.translatedRoot
    Elkies28.K28Q072.datum158.exponent Elkies28.K28Q072.datum159.exponent Elkies28.K28Q072.datum160.exponent
    Elkies28.K28Q072.datum158.root Elkies28.K28Q072.datum159.root Elkies28.K28Q072.datum160.root
    46375 46376 46377
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum158 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum158 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum158 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum159 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum159 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum159 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum160 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum160 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum160 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46377, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141385) =
      [(46375, 2), (46376, 2), (46377, 2)])

/-- Fully split scalar CSR row 141386, above 565597. -/
theorem row_141386 : ordinaryPi (FullData.A.row (141386 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 565597) := ⟨Elkies28.K28Q072.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141386 : Fin 149155) 565597
    Elkies28.K28Q072.datum161.translatedRoot Elkies28.K28Q072.datum162.translatedRoot Elkies28.K28Q072.datum163.translatedRoot
    Elkies28.K28Q072.datum161.exponent Elkies28.K28Q072.datum162.exponent Elkies28.K28Q072.datum163.exponent
    Elkies28.K28Q072.datum161.root Elkies28.K28Q072.datum162.root Elkies28.K28Q072.datum163.root
    46378 46379 46380
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum161 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum161 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum161 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum162 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum162 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum162 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum163 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum163 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum163 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46380, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141386) =
      [(46378, 2), (46379, 2), (46380, 2)])

/-- Fully split scalar CSR row 141387, above 565661. -/
theorem row_141387 : ordinaryPi (FullData.A.row (141387 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 565661) := ⟨Elkies28.K28Q072.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141387 : Fin 149155) 565661
    Elkies28.K28Q072.datum168.translatedRoot Elkies28.K28Q072.datum169.translatedRoot Elkies28.K28Q072.datum170.translatedRoot
    Elkies28.K28Q072.datum168.exponent Elkies28.K28Q072.datum169.exponent Elkies28.K28Q072.datum170.exponent
    Elkies28.K28Q072.datum168.root Elkies28.K28Q072.datum169.root Elkies28.K28Q072.datum170.root
    46385 46386 46387
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum168 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum168 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum168 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum169 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum169 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum169 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum170 ∈ Elkies28.K28C231.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum170 ∈ Elkies28.K28T00N028.rawData := by
        rw [Elkies28.K28T00N028.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum170 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46387, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141387) =
      [(46385, 2), (46386, 2), (46387, 2)])

/-- Fully split scalar CSR row 141388, above 565997. -/
theorem row_141388 : ordinaryPi (FullData.A.row (141388 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 565997) := ⟨Elkies28.K28Q072.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141388 : Fin 149155) 565997
    Elkies28.K28Q072.datum185.translatedRoot Elkies28.K28Q072.datum186.translatedRoot Elkies28.K28Q072.datum187.translatedRoot
    Elkies28.K28Q072.datum185.exponent Elkies28.K28Q072.datum186.exponent Elkies28.K28Q072.datum187.exponent
    Elkies28.K28Q072.datum185.root Elkies28.K28Q072.datum186.root Elkies28.K28Q072.datum187.root
    46402 46403 46404
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum185 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum185 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum185 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum186 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum186 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum186 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum187 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum187 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum187 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46404, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141388) =
      [(46402, 2), (46403, 2), (46404, 2)])

/-- Fully split scalar CSR row 141389, above 566089. -/
theorem row_141389 : ordinaryPi (FullData.A.row (141389 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 566089) := ⟨Elkies28.K28Q072.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141389 : Fin 149155) 566089
    Elkies28.K28Q072.datum190.translatedRoot Elkies28.K28Q072.datum191.translatedRoot Elkies28.K28Q072.datum192.translatedRoot
    Elkies28.K28Q072.datum190.exponent Elkies28.K28Q072.datum191.exponent Elkies28.K28Q072.datum192.exponent
    Elkies28.K28Q072.datum190.root Elkies28.K28Q072.datum191.root Elkies28.K28Q072.datum192.root
    46407 46408 46409
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum190 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum190 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum190 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum191 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum191 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum191 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum192 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum192 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum192 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46409, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141389) =
      [(46407, 2), (46408, 2), (46409, 2)])

/-- Fully split scalar CSR row 141390, above 566107. -/
theorem row_141390 : ordinaryPi (FullData.A.row (141390 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 566107) := ⟨Elkies28.K28Q072.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141390 : Fin 149155) 566107
    Elkies28.K28Q072.datum194.translatedRoot Elkies28.K28Q072.datum195.translatedRoot Elkies28.K28Q072.datum196.translatedRoot
    Elkies28.K28Q072.datum194.exponent Elkies28.K28Q072.datum195.exponent Elkies28.K28Q072.datum196.exponent
    Elkies28.K28Q072.datum194.root Elkies28.K28Q072.datum195.root Elkies28.K28Q072.datum196.root
    46411 46412 46413
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum194 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum194 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum194 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum195 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum195 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum195 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46412, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum196 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum196 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum196 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46413, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141390) =
      [(46411, 2), (46412, 2), (46413, 2)])

/-- Fully split scalar CSR row 141391, above 566429. -/
theorem row_141391 : ordinaryPi (FullData.A.row (141391 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 566429) := ⟨Elkies28.K28Q072.datum207.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141391 : Fin 149155) 566429
    Elkies28.K28Q072.datum207.translatedRoot Elkies28.K28Q072.datum208.translatedRoot Elkies28.K28Q072.datum209.translatedRoot
    Elkies28.K28Q072.datum207.exponent Elkies28.K28Q072.datum208.exponent Elkies28.K28Q072.datum209.exponent
    Elkies28.K28Q072.datum207.root Elkies28.K28Q072.datum208.root Elkies28.K28Q072.datum209.root
    46424 46425 46426
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum207 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum207 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum207 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum208 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum208 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum208 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum209 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum209 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum209 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46426, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141391) =
      [(46424, 2), (46425, 2), (46426, 2)])

/-- Fully split scalar CSR row 141392, above 566431. -/
theorem row_141392 : ordinaryPi (FullData.A.row (141392 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 566431) := ⟨Elkies28.K28Q072.datum210.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141392 : Fin 149155) 566431
    Elkies28.K28Q072.datum210.translatedRoot Elkies28.K28Q072.datum211.translatedRoot Elkies28.K28Q072.datum212.translatedRoot
    Elkies28.K28Q072.datum210.exponent Elkies28.K28Q072.datum211.exponent Elkies28.K28Q072.datum212.exponent
    Elkies28.K28Q072.datum210.root Elkies28.K28Q072.datum211.root Elkies28.K28Q072.datum212.root
    46427 46428 46429
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum210 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum210 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum210 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum211 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum211 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum211 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum212 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum212 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum212 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46429, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141392) =
      [(46427, 2), (46428, 2), (46429, 2)])

/-- Fully split scalar CSR row 141393, above 566521. -/
theorem row_141393 : ordinaryPi (FullData.A.row (141393 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 566521) := ⟨Elkies28.K28Q072.datum214.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141393 : Fin 149155) 566521
    Elkies28.K28Q072.datum214.translatedRoot Elkies28.K28Q072.datum215.translatedRoot Elkies28.K28Q072.datum216.translatedRoot
    Elkies28.K28Q072.datum214.exponent Elkies28.K28Q072.datum215.exponent Elkies28.K28Q072.datum216.exponent
    Elkies28.K28Q072.datum214.root Elkies28.K28Q072.datum215.root Elkies28.K28Q072.datum216.root
    46431 46432 46433
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum214 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum214 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum214 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum215 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum215 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum215 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum216 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum216 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum216 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46433, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141393) =
      [(46431, 2), (46432, 2), (46433, 2)])

/-- Fully split scalar CSR row 141394, above 566539. -/
theorem row_141394 : ordinaryPi (FullData.A.row (141394 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 566539) := ⟨Elkies28.K28Q072.datum218.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141394 : Fin 149155) 566539
    Elkies28.K28Q072.datum218.translatedRoot Elkies28.K28Q072.datum219.translatedRoot Elkies28.K28Q072.datum220.translatedRoot
    Elkies28.K28Q072.datum218.exponent Elkies28.K28Q072.datum219.exponent Elkies28.K28Q072.datum220.exponent
    Elkies28.K28Q072.datum218.root Elkies28.K28Q072.datum219.root Elkies28.K28Q072.datum220.root
    46435 46436 46437
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum218 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum218 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum218 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum219 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum219 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum219 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum220 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum220 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum220 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46437, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141394) =
      [(46435, 2), (46436, 2), (46437, 2)])

/-- Fully split scalar CSR row 141395, above 566617. -/
theorem row_141395 : ordinaryPi (FullData.A.row (141395 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 566617) := ⟨Elkies28.K28Q072.datum226.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141395 : Fin 149155) 566617
    Elkies28.K28Q072.datum226.translatedRoot Elkies28.K28Q072.datum227.translatedRoot Elkies28.K28Q072.datum228.translatedRoot
    Elkies28.K28Q072.datum226.exponent Elkies28.K28Q072.datum227.exponent Elkies28.K28Q072.datum228.exponent
    Elkies28.K28Q072.datum226.root Elkies28.K28Q072.datum227.root Elkies28.K28Q072.datum228.root
    46443 46444 46445
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum226 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum226 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum226 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum227 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum227 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum227 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum228 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum228 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum228 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46445, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141395) =
      [(46443, 2), (46444, 2), (46445, 2)])

/-- Fully split scalar CSR row 141396, above 566633. -/
theorem row_141396 : ordinaryPi (FullData.A.row (141396 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 566633) := ⟨Elkies28.K28Q072.datum229.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141396 : Fin 149155) 566633
    Elkies28.K28Q072.datum229.translatedRoot Elkies28.K28Q072.datum230.translatedRoot Elkies28.K28Q072.datum231.translatedRoot
    Elkies28.K28Q072.datum229.exponent Elkies28.K28Q072.datum230.exponent Elkies28.K28Q072.datum231.exponent
    Elkies28.K28Q072.datum229.root Elkies28.K28Q072.datum230.root Elkies28.K28Q072.datum231.root
    46446 46447 46448
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum229 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum229 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum229 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum230 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum230 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum230 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum231 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum231 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum231 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46448, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141396) =
      [(46446, 2), (46447, 2), (46448, 2)])

/-- Fully split scalar CSR row 141397, above 566681. -/
theorem row_141397 : ordinaryPi (FullData.A.row (141397 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 566681) := ⟨Elkies28.K28Q072.datum234.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141397 : Fin 149155) 566681
    Elkies28.K28Q072.datum234.translatedRoot Elkies28.K28Q072.datum235.translatedRoot Elkies28.K28Q072.datum236.translatedRoot
    Elkies28.K28Q072.datum234.exponent Elkies28.K28Q072.datum235.exponent Elkies28.K28Q072.datum236.exponent
    Elkies28.K28Q072.datum234.root Elkies28.K28Q072.datum235.root Elkies28.K28Q072.datum236.root
    46451 46452 46453
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum234 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum234 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum234 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum235 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum235 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum235 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum236 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum236 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum236 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46453, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141397) =
      [(46451, 2), (46452, 2), (46453, 2)])

/-- Fully split scalar CSR row 141398, above 566707. -/
theorem row_141398 : ordinaryPi (FullData.A.row (141398 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 566707) := ⟨Elkies28.K28Q072.datum239.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141398 : Fin 149155) 566707
    Elkies28.K28Q072.datum239.translatedRoot Elkies28.K28Q072.datum240.translatedRoot Elkies28.K28Q072.datum241.translatedRoot
    Elkies28.K28Q072.datum239.exponent Elkies28.K28Q072.datum240.exponent Elkies28.K28Q072.datum241.exponent
    Elkies28.K28Q072.datum239.root Elkies28.K28Q072.datum240.root Elkies28.K28Q072.datum241.root
    46456 46457 46458
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum239 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum239 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum239 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum240 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum240 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum240 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum241 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum241 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum241 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46458, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141398) =
      [(46456, 2), (46457, 2), (46458, 2)])

/-- Fully split scalar CSR row 141399, above 566719. -/
theorem row_141399 : ordinaryPi (FullData.A.row (141399 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 566719) := ⟨Elkies28.K28Q072.datum243.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141399 : Fin 149155) 566719
    Elkies28.K28Q072.datum243.translatedRoot Elkies28.K28Q072.datum244.translatedRoot Elkies28.K28Q072.datum245.translatedRoot
    Elkies28.K28Q072.datum243.exponent Elkies28.K28Q072.datum244.exponent Elkies28.K28Q072.datum245.exponent
    Elkies28.K28Q072.datum243.root Elkies28.K28Q072.datum244.root Elkies28.K28Q072.datum245.root
    46460 46461 46462
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum243 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum243 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum243 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum244 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum244 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum244 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum245 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum245 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum245 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46462, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141399) =
      [(46460, 2), (46461, 2), (46462, 2)])

/-- Fully split scalar CSR row 141400, above 566767. -/
theorem row_141400 : ordinaryPi (FullData.A.row (141400 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 566767) := ⟨Elkies28.K28Q072.datum248.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141400 : Fin 149155) 566767
    Elkies28.K28Q072.datum248.translatedRoot Elkies28.K28Q072.datum249.translatedRoot Elkies28.K28Q072.datum250.translatedRoot
    Elkies28.K28Q072.datum248.exponent Elkies28.K28Q072.datum249.exponent Elkies28.K28Q072.datum250.exponent
    Elkies28.K28Q072.datum248.root Elkies28.K28Q072.datum249.root Elkies28.K28Q072.datum250.root
    46465 46466 46467
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum248 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum248 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum248 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum249 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum249 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum249 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum250 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum250 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum250 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46467, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141400) =
      [(46465, 2), (46466, 2), (46467, 2)])

/-- Fully split scalar CSR row 141401, above 566821. -/
theorem row_141401 : ordinaryPi (FullData.A.row (141401 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 566821) := ⟨Elkies28.K28Q072.datum252.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141401 : Fin 149155) 566821
    Elkies28.K28Q072.datum252.translatedRoot Elkies28.K28Q072.datum253.translatedRoot Elkies28.K28Q072.datum254.translatedRoot
    Elkies28.K28Q072.datum252.exponent Elkies28.K28Q072.datum253.exponent Elkies28.K28Q072.datum254.exponent
    Elkies28.K28Q072.datum252.root Elkies28.K28Q072.datum253.root Elkies28.K28Q072.datum254.root
    46469 46470 46471
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum252 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum252 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum252 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum253 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum253 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum253 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46470, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum254 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum254 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum254 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46471, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141401) =
      [(46469, 2), (46470, 2), (46471, 2)])

/-- Fully split scalar CSR row 141402, above 566857. -/
theorem row_141402 : ordinaryPi (FullData.A.row (141402 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 566857) := ⟨Elkies28.K28Q072.datum257.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141402 : Fin 149155) 566857
    Elkies28.K28Q072.datum257.translatedRoot Elkies28.K28Q072.datum258.translatedRoot Elkies28.K28Q072.datum259.translatedRoot
    Elkies28.K28Q072.datum257.exponent Elkies28.K28Q072.datum258.exponent Elkies28.K28Q072.datum259.exponent
    Elkies28.K28Q072.datum257.root Elkies28.K28Q072.datum258.root Elkies28.K28Q072.datum259.root
    46474 46475 46476
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum257 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum257 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum257 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum258 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum258 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum258 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum259 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum259 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum259 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46476, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141402) =
      [(46474, 2), (46475, 2), (46476, 2)])

/-- Fully split scalar CSR row 141403, above 567031. -/
theorem row_141403 : ordinaryPi (FullData.A.row (141403 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 567031) := ⟨Elkies28.K28Q072.datum268.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141403 : Fin 149155) 567031
    Elkies28.K28Q072.datum268.translatedRoot Elkies28.K28Q072.datum269.translatedRoot Elkies28.K28Q072.datum270.translatedRoot
    Elkies28.K28Q072.datum268.exponent Elkies28.K28Q072.datum269.exponent Elkies28.K28Q072.datum270.exponent
    Elkies28.K28Q072.datum268.root Elkies28.K28Q072.datum269.root Elkies28.K28Q072.datum270.root
    46485 46486 46487
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum268 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum268 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum268 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum269 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum269 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum269 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum270 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum270 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum270 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46487, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141403) =
      [(46485, 2), (46486, 2), (46487, 2)])

/-- Fully split scalar CSR row 141404, above 567053. -/
theorem row_141404 : ordinaryPi (FullData.A.row (141404 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 567053) := ⟨Elkies28.K28Q072.datum271.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141404 : Fin 149155) 567053
    Elkies28.K28Q072.datum271.translatedRoot Elkies28.K28Q072.datum272.translatedRoot Elkies28.K28Q072.datum273.translatedRoot
    Elkies28.K28Q072.datum271.exponent Elkies28.K28Q072.datum272.exponent Elkies28.K28Q072.datum273.exponent
    Elkies28.K28Q072.datum271.root Elkies28.K28Q072.datum272.root Elkies28.K28Q072.datum273.root
    46488 46489 46490
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum271 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum271 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum271 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum272 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum272 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum272 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum273 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum273 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum273 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46490, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141404) =
      [(46488, 2), (46489, 2), (46490, 2)])

/-- Fully split scalar CSR row 141405, above 567059. -/
theorem row_141405 : ordinaryPi (FullData.A.row (141405 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 567059) := ⟨Elkies28.K28Q072.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141405 : Fin 149155) 567059
    Elkies28.K28Q072.datum274.translatedRoot Elkies28.K28Q072.datum275.translatedRoot Elkies28.K28Q072.datum276.translatedRoot
    Elkies28.K28Q072.datum274.exponent Elkies28.K28Q072.datum275.exponent Elkies28.K28Q072.datum276.exponent
    Elkies28.K28Q072.datum274.root Elkies28.K28Q072.datum275.root Elkies28.K28Q072.datum276.root
    46491 46492 46493
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum274 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum274 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum274 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46491, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum275 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum275 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum275 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum276 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum276 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum276 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46493, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141405) =
      [(46491, 2), (46492, 2), (46493, 2)])

/-- Fully split scalar CSR row 141406, above 567067. -/
theorem row_141406 : ordinaryPi (FullData.A.row (141406 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 567067) := ⟨Elkies28.K28Q072.datum277.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141406 : Fin 149155) 567067
    Elkies28.K28Q072.datum277.translatedRoot Elkies28.K28Q072.datum278.translatedRoot Elkies28.K28Q072.datum279.translatedRoot
    Elkies28.K28Q072.datum277.exponent Elkies28.K28Q072.datum278.exponent Elkies28.K28Q072.datum279.exponent
    Elkies28.K28Q072.datum277.root Elkies28.K28Q072.datum278.root Elkies28.K28Q072.datum279.root
    46494 46495 46496
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum277 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum277 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum277 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum278 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum278 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum278 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum279 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum279 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum279 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46496, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141406) =
      [(46494, 2), (46495, 2), (46496, 2)])

/-- Fully split scalar CSR row 141407, above 567143. -/
theorem row_141407 : ordinaryPi (FullData.A.row (141407 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 567143) := ⟨Elkies28.K28Q072.datum284.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141407 : Fin 149155) 567143
    Elkies28.K28Q072.datum284.translatedRoot Elkies28.K28Q072.datum285.translatedRoot Elkies28.K28Q072.datum286.translatedRoot
    Elkies28.K28Q072.datum284.exponent Elkies28.K28Q072.datum285.exponent Elkies28.K28Q072.datum286.exponent
    Elkies28.K28Q072.datum284.root Elkies28.K28Q072.datum285.root Elkies28.K28Q072.datum286.root
    46501 46502 46503
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum284 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum284 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum284 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum285 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum285 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum285 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum286 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum286 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum286 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46503, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141407) =
      [(46501, 2), (46502, 2), (46503, 2)])

/-- Fully split scalar CSR row 141408, above 567179. -/
theorem row_141408 : ordinaryPi (FullData.A.row (141408 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 567179) := ⟨Elkies28.K28Q072.datum287.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141408 : Fin 149155) 567179
    Elkies28.K28Q072.datum287.translatedRoot Elkies28.K28Q072.datum288.translatedRoot Elkies28.K28Q072.datum289.translatedRoot
    Elkies28.K28Q072.datum287.exponent Elkies28.K28Q072.datum288.exponent Elkies28.K28Q072.datum289.exponent
    Elkies28.K28Q072.datum287.root Elkies28.K28Q072.datum288.root Elkies28.K28Q072.datum289.root
    46504 46505 46506
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum287 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum287 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum287 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum288 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum288 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum288 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46505, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum289 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum289 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum289 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46506, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141408) =
      [(46504, 2), (46505, 2), (46506, 2)])

/-- Fully split scalar CSR row 141409, above 567187. -/
theorem row_141409 : ordinaryPi (FullData.A.row (141409 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 567187) := ⟨Elkies28.K28Q072.datum290.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141409 : Fin 149155) 567187
    Elkies28.K28Q072.datum290.translatedRoot Elkies28.K28Q072.datum291.translatedRoot Elkies28.K28Q072.datum292.translatedRoot
    Elkies28.K28Q072.datum290.exponent Elkies28.K28Q072.datum291.exponent Elkies28.K28Q072.datum292.exponent
    Elkies28.K28Q072.datum290.root Elkies28.K28Q072.datum291.root Elkies28.K28Q072.datum292.root
    46507 46508 46509
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum290 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum290 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum290 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum291 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum291 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum291 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum292 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum292 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum292 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46509, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141409) =
      [(46507, 2), (46508, 2), (46509, 2)])

/-- Fully split scalar CSR row 141410, above 567383. -/
theorem row_141410 : ordinaryPi (FullData.A.row (141410 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 567383) := ⟨Elkies28.K28Q072.datum297.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141410 : Fin 149155) 567383
    Elkies28.K28Q072.datum297.translatedRoot Elkies28.K28Q072.datum298.translatedRoot Elkies28.K28Q072.datum299.translatedRoot
    Elkies28.K28Q072.datum297.exponent Elkies28.K28Q072.datum298.exponent Elkies28.K28Q072.datum299.exponent
    Elkies28.K28Q072.datum297.root Elkies28.K28Q072.datum298.root Elkies28.K28Q072.datum299.root
    46514 46515 46516
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum297 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum297 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum297 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum298 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum298 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum298 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum299 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum299 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum299 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46516, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141410) =
      [(46514, 2), (46515, 2), (46516, 2)])

/-- Fully split scalar CSR row 141411, above 567401. -/
theorem row_141411 : ordinaryPi (FullData.A.row (141411 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 567401) := ⟨Elkies28.K28Q072.datum300.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141411 : Fin 149155) 567401
    Elkies28.K28Q072.datum300.translatedRoot Elkies28.K28Q072.datum301.translatedRoot Elkies28.K28Q072.datum302.translatedRoot
    Elkies28.K28Q072.datum300.exponent Elkies28.K28Q072.datum301.exponent Elkies28.K28Q072.datum302.exponent
    Elkies28.K28Q072.datum300.root Elkies28.K28Q072.datum301.root Elkies28.K28Q072.datum302.root
    46517 46518 46519
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum300 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum300 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum300 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum301 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum301 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum301 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum302 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum302 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum302 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46519, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141411) =
      [(46517, 2), (46518, 2), (46519, 2)])

/-- Fully split scalar CSR row 141412, above 567407. -/
theorem row_141412 : ordinaryPi (FullData.A.row (141412 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 567407) := ⟨Elkies28.K28Q072.datum303.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141412 : Fin 149155) 567407
    Elkies28.K28Q072.datum303.translatedRoot Elkies28.K28Q072.datum304.translatedRoot Elkies28.K28Q072.datum305.translatedRoot
    Elkies28.K28Q072.datum303.exponent Elkies28.K28Q072.datum304.exponent Elkies28.K28Q072.datum305.exponent
    Elkies28.K28Q072.datum303.root Elkies28.K28Q072.datum304.root Elkies28.K28Q072.datum305.root
    46520 46521 46522
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum303 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum303 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum303 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum304 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum304 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum304 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum305 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum305 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum305 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46522, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141412) =
      [(46520, 2), (46521, 2), (46522, 2)])

/-- Fully split scalar CSR row 141413, above 567439. -/
theorem row_141413 : ordinaryPi (FullData.A.row (141413 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 567439) := ⟨Elkies28.K28Q072.datum306.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141413 : Fin 149155) 567439
    Elkies28.K28Q072.datum306.translatedRoot Elkies28.K28Q072.datum307.translatedRoot Elkies28.K28Q072.datum308.translatedRoot
    Elkies28.K28Q072.datum306.exponent Elkies28.K28Q072.datum307.exponent Elkies28.K28Q072.datum308.exponent
    Elkies28.K28Q072.datum306.root Elkies28.K28Q072.datum307.root Elkies28.K28Q072.datum308.root
    46523 46524 46525
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum306 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum306 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum306 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum307 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum307 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum307 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum308 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum308 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum308 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46525, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141413) =
      [(46523, 2), (46524, 2), (46525, 2)])

/-- Fully split scalar CSR row 141414, above 567487. -/
theorem row_141414 : ordinaryPi (FullData.A.row (141414 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 567487) := ⟨Elkies28.K28Q072.datum311.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141414 : Fin 149155) 567487
    Elkies28.K28Q072.datum311.translatedRoot Elkies28.K28Q072.datum312.translatedRoot Elkies28.K28Q072.datum313.translatedRoot
    Elkies28.K28Q072.datum311.exponent Elkies28.K28Q072.datum312.exponent Elkies28.K28Q072.datum313.exponent
    Elkies28.K28Q072.datum311.root Elkies28.K28Q072.datum312.root Elkies28.K28Q072.datum313.root
    46528 46529 46530
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum311 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum311 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum311 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum312 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum312 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum312 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46529, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum313 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum313 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum313 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46530, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141414) =
      [(46528, 2), (46529, 2), (46530, 2)])

/-- Fully split scalar CSR row 141415, above 567527. -/
theorem row_141415 : ordinaryPi (FullData.A.row (141415 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 567527) := ⟨Elkies28.K28Q072.datum315.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141415 : Fin 149155) 567527
    Elkies28.K28Q072.datum315.translatedRoot Elkies28.K28Q072.datum316.translatedRoot Elkies28.K28Q072.datum317.translatedRoot
    Elkies28.K28Q072.datum315.exponent Elkies28.K28Q072.datum316.exponent Elkies28.K28Q072.datum317.exponent
    Elkies28.K28Q072.datum315.root Elkies28.K28Q072.datum316.root Elkies28.K28Q072.datum317.root
    46532 46533 46534
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum315 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum315 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum315 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum316 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum316 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum316 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum317 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum317 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum317 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46534, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141415) =
      [(46532, 2), (46533, 2), (46534, 2)])

/-- Fully split scalar CSR row 141416, above 567649. -/
theorem row_141416 : ordinaryPi (FullData.A.row (141416 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 567649) := ⟨Elkies28.K28Q072.datum324.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141416 : Fin 149155) 567649
    Elkies28.K28Q072.datum324.translatedRoot Elkies28.K28Q072.datum325.translatedRoot Elkies28.K28Q072.datum326.translatedRoot
    Elkies28.K28Q072.datum324.exponent Elkies28.K28Q072.datum325.exponent Elkies28.K28Q072.datum326.exponent
    Elkies28.K28Q072.datum324.root Elkies28.K28Q072.datum325.root Elkies28.K28Q072.datum326.root
    46541 46542 46543
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum324 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum324 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum324 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum325 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum325 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum325 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum326 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum326 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum326 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46543, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141416) =
      [(46541, 2), (46542, 2), (46543, 2)])

/-- Fully split scalar CSR row 141417, above 567661. -/
theorem row_141417 : ordinaryPi (FullData.A.row (141417 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 567661) := ⟨Elkies28.K28Q072.datum328.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141417 : Fin 149155) 567661
    Elkies28.K28Q072.datum328.translatedRoot Elkies28.K28Q072.datum329.translatedRoot Elkies28.K28Q072.datum330.translatedRoot
    Elkies28.K28Q072.datum328.exponent Elkies28.K28Q072.datum329.exponent Elkies28.K28Q072.datum330.exponent
    Elkies28.K28Q072.datum328.root Elkies28.K28Q072.datum329.root Elkies28.K28Q072.datum330.root
    46545 46546 46547
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum328 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum328 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum328 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum329 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum329 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum329 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum330 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum330 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum330 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46547, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141417) =
      [(46545, 2), (46546, 2), (46547, 2)])

/-- Fully split scalar CSR row 141418, above 567811. -/
theorem row_141418 : ordinaryPi (FullData.A.row (141418 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 567811) := ⟨Elkies28.K28Q072.datum336.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141418 : Fin 149155) 567811
    Elkies28.K28Q072.datum336.translatedRoot Elkies28.K28Q072.datum337.translatedRoot Elkies28.K28Q072.datum338.translatedRoot
    Elkies28.K28Q072.datum336.exponent Elkies28.K28Q072.datum337.exponent Elkies28.K28Q072.datum338.exponent
    Elkies28.K28Q072.datum336.root Elkies28.K28Q072.datum337.root Elkies28.K28Q072.datum338.root
    46553 46554 46555
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum336 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum336 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum336 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum337 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum337 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum337 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum338 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum338 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum338 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46555, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141418) =
      [(46553, 2), (46554, 2), (46555, 2)])

/-- Fully split scalar CSR row 141419, above 568189. -/
theorem row_141419 : ordinaryPi (FullData.A.row (141419 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 568189) := ⟨Elkies28.K28Q072.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141419 : Fin 149155) 568189
    Elkies28.K28Q072.datum359.translatedRoot Elkies28.K28Q072.datum360.translatedRoot Elkies28.K28Q072.datum361.translatedRoot
    Elkies28.K28Q072.datum359.exponent Elkies28.K28Q072.datum360.exponent Elkies28.K28Q072.datum361.exponent
    Elkies28.K28Q072.datum359.root Elkies28.K28Q072.datum360.root Elkies28.K28Q072.datum361.root
    46576 46577 46578
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum359 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum359 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum359 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum360 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum360 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum360 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum361 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum361 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum361 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46578, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141419) =
      [(46576, 2), (46577, 2), (46578, 2)])

/-- Fully split scalar CSR row 141420, above 568193. -/
theorem row_141420 : ordinaryPi (FullData.A.row (141420 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 568193) := ⟨Elkies28.K28Q072.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141420 : Fin 149155) 568193
    Elkies28.K28Q072.datum362.translatedRoot Elkies28.K28Q072.datum363.translatedRoot Elkies28.K28Q072.datum364.translatedRoot
    Elkies28.K28Q072.datum362.exponent Elkies28.K28Q072.datum363.exponent Elkies28.K28Q072.datum364.exponent
    Elkies28.K28Q072.datum362.root Elkies28.K28Q072.datum363.root Elkies28.K28Q072.datum364.root
    46579 46580 46581
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum362 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum362 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum362 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum363 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum363 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum363 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum364 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum364 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum364 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46581, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141420) =
      [(46579, 2), (46580, 2), (46581, 2)])

/-- Fully split scalar CSR row 141421, above 568207. -/
theorem row_141421 : ordinaryPi (FullData.A.row (141421 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 568207) := ⟨Elkies28.K28Q072.datum366.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141421 : Fin 149155) 568207
    Elkies28.K28Q072.datum366.translatedRoot Elkies28.K28Q072.datum367.translatedRoot Elkies28.K28Q072.datum368.translatedRoot
    Elkies28.K28Q072.datum366.exponent Elkies28.K28Q072.datum367.exponent Elkies28.K28Q072.datum368.exponent
    Elkies28.K28Q072.datum366.root Elkies28.K28Q072.datum367.root Elkies28.K28Q072.datum368.root
    46583 46584 46585
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum366 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum366 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum366 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum367 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum367 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum367 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46584, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum368 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum368 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum368 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46585, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141421) =
      [(46583, 2), (46584, 2), (46585, 2)])

/-- Fully split scalar CSR row 141422, above 568433. -/
theorem row_141422 : ordinaryPi (FullData.A.row (141422 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 568433) := ⟨Elkies28.K28Q072.datum378.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141422 : Fin 149155) 568433
    Elkies28.K28Q072.datum378.translatedRoot Elkies28.K28Q072.datum379.translatedRoot Elkies28.K28Q072.datum380.translatedRoot
    Elkies28.K28Q072.datum378.exponent Elkies28.K28Q072.datum379.exponent Elkies28.K28Q072.datum380.exponent
    Elkies28.K28Q072.datum378.root Elkies28.K28Q072.datum379.root Elkies28.K28Q072.datum380.root
    46595 46596 46597
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum378 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum378 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum378 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum379 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum379 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum379 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum380 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum380 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum380 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46597, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141422) =
      [(46595, 2), (46596, 2), (46597, 2)])

/-- Fully split scalar CSR row 141423, above 568441. -/
theorem row_141423 : ordinaryPi (FullData.A.row (141423 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 568441) := ⟨Elkies28.K28Q072.datum382.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141423 : Fin 149155) 568441
    Elkies28.K28Q072.datum382.translatedRoot Elkies28.K28Q072.datum383.translatedRoot Elkies28.K28Q072.datum384.translatedRoot
    Elkies28.K28Q072.datum382.exponent Elkies28.K28Q072.datum383.exponent Elkies28.K28Q072.datum384.exponent
    Elkies28.K28Q072.datum382.root Elkies28.K28Q072.datum383.root Elkies28.K28Q072.datum384.root
    46599 46600 46601
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum382 ∈ Elkies28.K28C232.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum382 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum382 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum383 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum383 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum383 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46600, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum384 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum384 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum384 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46601, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141423) =
      [(46599, 2), (46600, 2), (46601, 2)])

/-- Fully split scalar CSR row 141424, above 568481. -/
theorem row_141424 : ordinaryPi (FullData.A.row (141424 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 568481) := ⟨Elkies28.K28Q072.datum387.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141424 : Fin 149155) 568481
    Elkies28.K28Q072.datum387.translatedRoot Elkies28.K28Q072.datum388.translatedRoot Elkies28.K28Q072.datum389.translatedRoot
    Elkies28.K28Q072.datum387.exponent Elkies28.K28Q072.datum388.exponent Elkies28.K28Q072.datum389.exponent
    Elkies28.K28Q072.datum387.root Elkies28.K28Q072.datum388.root Elkies28.K28Q072.datum389.root
    46604 46605 46606
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum387 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum387 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum387 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum388 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum388 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum388 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum389 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum389 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum389 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46606, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141424) =
      [(46604, 2), (46605, 2), (46606, 2)])

/-- Fully split scalar CSR row 141425, above 568577. -/
theorem row_141425 : ordinaryPi (FullData.A.row (141425 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 568577) := ⟨Elkies28.K28Q072.datum393.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141425 : Fin 149155) 568577
    Elkies28.K28Q072.datum393.translatedRoot Elkies28.K28Q072.datum394.translatedRoot Elkies28.K28Q072.datum395.translatedRoot
    Elkies28.K28Q072.datum393.exponent Elkies28.K28Q072.datum394.exponent Elkies28.K28Q072.datum395.exponent
    Elkies28.K28Q072.datum393.root Elkies28.K28Q072.datum394.root Elkies28.K28Q072.datum395.root
    46610 46611 46612
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum393 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum393 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum393 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46610, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum394 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum394 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum394 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46611, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum395 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum395 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum395 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q072.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46612, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141425) =
      [(46610, 2), (46611, 2), (46612, 2)])

/-- Fully split scalar CSR row 141426, above 568669. -/
theorem row_141426 : ordinaryPi (FullData.A.row (141426 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 568669) := ⟨Elkies28.K28Q073.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141426 : Fin 149155) 568669
    Elkies28.K28Q073.datum000.translatedRoot Elkies28.K28Q073.datum001.translatedRoot Elkies28.K28Q073.datum002.translatedRoot
    Elkies28.K28Q073.datum000.exponent Elkies28.K28Q073.datum001.exponent Elkies28.K28Q073.datum002.exponent
    Elkies28.K28Q073.datum000.root Elkies28.K28Q073.datum001.root Elkies28.K28Q073.datum002.root
    46617 46618 46619
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum000 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum000 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum000 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46617, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum001 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum001 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum001 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46618, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum002 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum002 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum002 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46619, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141426) =
      [(46617, 2), (46618, 2), (46619, 2)])

/-- Fully split scalar CSR row 141427, above 568709. -/
theorem row_141427 : ordinaryPi (FullData.A.row (141427 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 568709) := ⟨Elkies28.K28Q073.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141427 : Fin 149155) 568709
    Elkies28.K28Q073.datum005.translatedRoot Elkies28.K28Q073.datum006.translatedRoot Elkies28.K28Q073.datum007.translatedRoot
    Elkies28.K28Q073.datum005.exponent Elkies28.K28Q073.datum006.exponent Elkies28.K28Q073.datum007.exponent
    Elkies28.K28Q073.datum005.root Elkies28.K28Q073.datum006.root Elkies28.K28Q073.datum007.root
    46622 46623 46624
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum005 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum005 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum005 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum006 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum006 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum006 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum007 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum007 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum007 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46624, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141427) =
      [(46622, 2), (46623, 2), (46624, 2)])

/-- Fully split scalar CSR row 141428, above 568723. -/
theorem row_141428 : ordinaryPi (FullData.A.row (141428 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 568723) := ⟨Elkies28.K28Q073.datum008.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141428 : Fin 149155) 568723
    Elkies28.K28Q073.datum008.translatedRoot Elkies28.K28Q073.datum009.translatedRoot Elkies28.K28Q073.datum010.translatedRoot
    Elkies28.K28Q073.datum008.exponent Elkies28.K28Q073.datum009.exponent Elkies28.K28Q073.datum010.exponent
    Elkies28.K28Q073.datum008.root Elkies28.K28Q073.datum009.root Elkies28.K28Q073.datum010.root
    46625 46626 46627
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum008 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum008 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum008 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum009 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum009 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum009 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46626, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum010 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum010 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum010 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46627, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141428) =
      [(46625, 2), (46626, 2), (46627, 2)])

/-- Fully split scalar CSR row 141429, above 568831. -/
theorem row_141429 : ordinaryPi (FullData.A.row (141429 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 568831) := ⟨Elkies28.K28Q073.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141429 : Fin 149155) 568831
    Elkies28.K28Q073.datum013.translatedRoot Elkies28.K28Q073.datum014.translatedRoot Elkies28.K28Q073.datum015.translatedRoot
    Elkies28.K28Q073.datum013.exponent Elkies28.K28Q073.datum014.exponent Elkies28.K28Q073.datum015.exponent
    Elkies28.K28Q073.datum013.root Elkies28.K28Q073.datum014.root Elkies28.K28Q073.datum015.root
    46630 46631 46632
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum013 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum013 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum013 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum014 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum014 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum014 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum015 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum015 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum015 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46632, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141429) =
      [(46630, 2), (46631, 2), (46632, 2)])

/-- Fully split scalar CSR row 141430, above 568907. -/
theorem row_141430 : ordinaryPi (FullData.A.row (141430 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 568907) := ⟨Elkies28.K28Q073.datum017.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141430 : Fin 149155) 568907
    Elkies28.K28Q073.datum017.translatedRoot Elkies28.K28Q073.datum018.translatedRoot Elkies28.K28Q073.datum019.translatedRoot
    Elkies28.K28Q073.datum017.exponent Elkies28.K28Q073.datum018.exponent Elkies28.K28Q073.datum019.exponent
    Elkies28.K28Q073.datum017.root Elkies28.K28Q073.datum018.root Elkies28.K28Q073.datum019.root
    46634 46635 46636
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum017 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum017 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum017 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum018 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum018 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum018 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum019 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum019 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum019 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46636, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141430) =
      [(46634, 2), (46635, 2), (46636, 2)])

/-- Fully split scalar CSR row 141431, above 568979. -/
theorem row_141431 : ordinaryPi (FullData.A.row (141431 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 568979) := ⟨Elkies28.K28Q073.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141431 : Fin 149155) 568979
    Elkies28.K28Q073.datum022.translatedRoot Elkies28.K28Q073.datum023.translatedRoot Elkies28.K28Q073.datum024.translatedRoot
    Elkies28.K28Q073.datum022.exponent Elkies28.K28Q073.datum023.exponent Elkies28.K28Q073.datum024.exponent
    Elkies28.K28Q073.datum022.root Elkies28.K28Q073.datum023.root Elkies28.K28Q073.datum024.root
    46639 46640 46641
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum022 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum022 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum022 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum023 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum023 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum023 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum024 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum024 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum024 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46641, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141431) =
      [(46639, 2), (46640, 2), (46641, 2)])

/-- Fully split scalar CSR row 141432, above 568991. -/
theorem row_141432 : ordinaryPi (FullData.A.row (141432 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 568991) := ⟨Elkies28.K28Q073.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141432 : Fin 149155) 568991
    Elkies28.K28Q073.datum026.translatedRoot Elkies28.K28Q073.datum027.translatedRoot Elkies28.K28Q073.datum028.translatedRoot
    Elkies28.K28Q073.datum026.exponent Elkies28.K28Q073.datum027.exponent Elkies28.K28Q073.datum028.exponent
    Elkies28.K28Q073.datum026.root Elkies28.K28Q073.datum027.root Elkies28.K28Q073.datum028.root
    46643 46644 46645
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum026 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum026 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum026 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum027 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum027 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum027 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum028 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum028 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum028 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46645, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141432) =
      [(46643, 2), (46644, 2), (46645, 2)])

/-- Fully split scalar CSR row 141433, above 569003. -/
theorem row_141433 : ordinaryPi (FullData.A.row (141433 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 569003) := ⟨Elkies28.K28Q073.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141433 : Fin 149155) 569003
    Elkies28.K28Q073.datum029.translatedRoot Elkies28.K28Q073.datum030.translatedRoot Elkies28.K28Q073.datum031.translatedRoot
    Elkies28.K28Q073.datum029.exponent Elkies28.K28Q073.datum030.exponent Elkies28.K28Q073.datum031.exponent
    Elkies28.K28Q073.datum029.root Elkies28.K28Q073.datum030.root Elkies28.K28Q073.datum031.root
    46646 46647 46648
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum029 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum029 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum029 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum030 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum030 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum030 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum031 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum031 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum031 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46648, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141433) =
      [(46646, 2), (46647, 2), (46648, 2)])

/-- Fully split scalar CSR row 141434, above 569057. -/
theorem row_141434 : ordinaryPi (FullData.A.row (141434 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 569057) := ⟨Elkies28.K28Q073.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141434 : Fin 149155) 569057
    Elkies28.K28Q073.datum035.translatedRoot Elkies28.K28Q073.datum036.translatedRoot Elkies28.K28Q073.datum037.translatedRoot
    Elkies28.K28Q073.datum035.exponent Elkies28.K28Q073.datum036.exponent Elkies28.K28Q073.datum037.exponent
    Elkies28.K28Q073.datum035.root Elkies28.K28Q073.datum036.root Elkies28.K28Q073.datum037.root
    46652 46653 46654
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum035 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum035 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum035 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46652, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum036 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum036 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum036 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum037 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum037 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum037 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46654, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141434) =
      [(46652, 2), (46653, 2), (46654, 2)])

/-- Fully split scalar CSR row 141435, above 569117. -/
theorem row_141435 : ordinaryPi (FullData.A.row (141435 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 569117) := ⟨Elkies28.K28Q073.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141435 : Fin 149155) 569117
    Elkies28.K28Q073.datum041.translatedRoot Elkies28.K28Q073.datum042.translatedRoot Elkies28.K28Q073.datum043.translatedRoot
    Elkies28.K28Q073.datum041.exponent Elkies28.K28Q073.datum042.exponent Elkies28.K28Q073.datum043.exponent
    Elkies28.K28Q073.datum041.root Elkies28.K28Q073.datum042.root Elkies28.K28Q073.datum043.root
    46658 46659 46660
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum041 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum041 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum041 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum042 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum042 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum042 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum043 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum043 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum043 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46660, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141435) =
      [(46658, 2), (46659, 2), (46660, 2)])

/-- Fully split scalar CSR row 141436, above 569201. -/
theorem row_141436 : ordinaryPi (FullData.A.row (141436 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 569201) := ⟨Elkies28.K28Q073.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141436 : Fin 149155) 569201
    Elkies28.K28Q073.datum047.translatedRoot Elkies28.K28Q073.datum048.translatedRoot Elkies28.K28Q073.datum049.translatedRoot
    Elkies28.K28Q073.datum047.exponent Elkies28.K28Q073.datum048.exponent Elkies28.K28Q073.datum049.exponent
    Elkies28.K28Q073.datum047.root Elkies28.K28Q073.datum048.root Elkies28.K28Q073.datum049.root
    46664 46665 46666
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum047 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum047 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum047 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum048 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum048 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum048 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum049 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum049 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum049 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46666, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141436) =
      [(46664, 2), (46665, 2), (46666, 2)])

/-- Fully split scalar CSR row 141437, above 569533. -/
theorem row_141437 : ordinaryPi (FullData.A.row (141437 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 569533) := ⟨Elkies28.K28Q073.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141437 : Fin 149155) 569533
    Elkies28.K28Q073.datum063.translatedRoot Elkies28.K28Q073.datum064.translatedRoot Elkies28.K28Q073.datum065.translatedRoot
    Elkies28.K28Q073.datum063.exponent Elkies28.K28Q073.datum064.exponent Elkies28.K28Q073.datum065.exponent
    Elkies28.K28Q073.datum063.root Elkies28.K28Q073.datum064.root Elkies28.K28Q073.datum065.root
    46680 46681 46682
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum063 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum063 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum063 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum064 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum064 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum064 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum065 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum065 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum065 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46682, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141437) =
      [(46680, 2), (46681, 2), (46682, 2)])

/-- Fully split scalar CSR row 141438, above 569573. -/
theorem row_141438 : ordinaryPi (FullData.A.row (141438 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 569573) := ⟨Elkies28.K28Q073.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141438 : Fin 149155) 569573
    Elkies28.K28Q073.datum066.translatedRoot Elkies28.K28Q073.datum067.translatedRoot Elkies28.K28Q073.datum068.translatedRoot
    Elkies28.K28Q073.datum066.exponent Elkies28.K28Q073.datum067.exponent Elkies28.K28Q073.datum068.exponent
    Elkies28.K28Q073.datum066.root Elkies28.K28Q073.datum067.root Elkies28.K28Q073.datum068.root
    46683 46684 46685
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum066 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum066 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum066 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46683, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum067 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum067 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum067 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum068 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum068 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum068 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46685, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141438) =
      [(46683, 2), (46684, 2), (46685, 2)])

/-- Fully split scalar CSR row 141439, above 569579. -/
theorem row_141439 : ordinaryPi (FullData.A.row (141439 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 569579) := ⟨Elkies28.K28Q073.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141439 : Fin 149155) 569579
    Elkies28.K28Q073.datum069.translatedRoot Elkies28.K28Q073.datum070.translatedRoot Elkies28.K28Q073.datum071.translatedRoot
    Elkies28.K28Q073.datum069.exponent Elkies28.K28Q073.datum070.exponent Elkies28.K28Q073.datum071.exponent
    Elkies28.K28Q073.datum069.root Elkies28.K28Q073.datum070.root Elkies28.K28Q073.datum071.root
    46686 46687 46688
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum069 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum069 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum069 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46686, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum070 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum070 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum070 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum071 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum071 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum071 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46688, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141439) =
      [(46686, 2), (46687, 2), (46688, 2)])

/-- Fully split scalar CSR row 141440, above 569599. -/
theorem row_141440 : ordinaryPi (FullData.A.row (141440 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 569599) := ⟨Elkies28.K28Q073.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141440 : Fin 149155) 569599
    Elkies28.K28Q073.datum072.translatedRoot Elkies28.K28Q073.datum073.translatedRoot Elkies28.K28Q073.datum074.translatedRoot
    Elkies28.K28Q073.datum072.exponent Elkies28.K28Q073.datum073.exponent Elkies28.K28Q073.datum074.exponent
    Elkies28.K28Q073.datum072.root Elkies28.K28Q073.datum073.root Elkies28.K28Q073.datum074.root
    46689 46690 46691
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum072 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum072 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum072 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum073 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum073 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum073 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum074 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum074 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum074 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46691, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141440) =
      [(46689, 2), (46690, 2), (46691, 2)])

/-- Fully split scalar CSR row 141441, above 569617. -/
theorem row_141441 : ordinaryPi (FullData.A.row (141441 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 569617) := ⟨Elkies28.K28Q073.datum077.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141441 : Fin 149155) 569617
    Elkies28.K28Q073.datum077.translatedRoot Elkies28.K28Q073.datum078.translatedRoot Elkies28.K28Q073.datum079.translatedRoot
    Elkies28.K28Q073.datum077.exponent Elkies28.K28Q073.datum078.exponent Elkies28.K28Q073.datum079.exponent
    Elkies28.K28Q073.datum077.root Elkies28.K28Q073.datum078.root Elkies28.K28Q073.datum079.root
    46694 46695 46696
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum077 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum077 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum077 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum078 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum078 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum078 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum079 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum079 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum079 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46696, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141441) =
      [(46694, 2), (46695, 2), (46696, 2)])

/-- Fully split scalar CSR row 141442, above 569717. -/
theorem row_141442 : ordinaryPi (FullData.A.row (141442 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 569717) := ⟨Elkies28.K28Q073.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141442 : Fin 149155) 569717
    Elkies28.K28Q073.datum084.translatedRoot Elkies28.K28Q073.datum085.translatedRoot Elkies28.K28Q073.datum086.translatedRoot
    Elkies28.K28Q073.datum084.exponent Elkies28.K28Q073.datum085.exponent Elkies28.K28Q073.datum086.exponent
    Elkies28.K28Q073.datum084.root Elkies28.K28Q073.datum085.root Elkies28.K28Q073.datum086.root
    46701 46702 46703
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum084 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum084 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum084 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum085 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum085 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum085 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46702, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum086 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum086 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum086 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46703, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141442) =
      [(46701, 2), (46702, 2), (46703, 2)])

/-- Fully split scalar CSR row 141443, above 569729. -/
theorem row_141443 : ordinaryPi (FullData.A.row (141443 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 569729) := ⟨Elkies28.K28Q073.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141443 : Fin 149155) 569729
    Elkies28.K28Q073.datum087.translatedRoot Elkies28.K28Q073.datum088.translatedRoot Elkies28.K28Q073.datum089.translatedRoot
    Elkies28.K28Q073.datum087.exponent Elkies28.K28Q073.datum088.exponent Elkies28.K28Q073.datum089.exponent
    Elkies28.K28Q073.datum087.root Elkies28.K28Q073.datum088.root Elkies28.K28Q073.datum089.root
    46704 46705 46706
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum087 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum087 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum087 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum088 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum088 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum088 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum089 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum089 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum089 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46706, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141443) =
      [(46704, 2), (46705, 2), (46706, 2)])

/-- Fully split scalar CSR row 141444, above 569771. -/
theorem row_141444 : ordinaryPi (FullData.A.row (141444 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 569771) := ⟨Elkies28.K28Q073.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141444 : Fin 149155) 569771
    Elkies28.K28Q073.datum091.translatedRoot Elkies28.K28Q073.datum092.translatedRoot Elkies28.K28Q073.datum093.translatedRoot
    Elkies28.K28Q073.datum091.exponent Elkies28.K28Q073.datum092.exponent Elkies28.K28Q073.datum093.exponent
    Elkies28.K28Q073.datum091.root Elkies28.K28Q073.datum092.root Elkies28.K28Q073.datum093.root
    46708 46709 46710
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum091 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum091 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum091 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum092 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum092 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum092 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum093 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum093 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum093 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46710, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141444) =
      [(46708, 2), (46709, 2), (46710, 2)])

/-- Fully split scalar CSR row 141445, above 569893. -/
theorem row_141445 : ordinaryPi (FullData.A.row (141445 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 569893) := ⟨Elkies28.K28Q073.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (141445 : Fin 149155) 569893
    Elkies28.K28Q073.datum103.translatedRoot Elkies28.K28Q073.datum104.translatedRoot Elkies28.K28Q073.datum105.translatedRoot
    Elkies28.K28Q073.datum103.exponent Elkies28.K28Q073.datum104.exponent Elkies28.K28Q073.datum105.exponent
    Elkies28.K28Q073.datum103.root Elkies28.K28Q073.datum104.root Elkies28.K28Q073.datum105.root
    46720 46721 46722
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum103 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum103 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum103 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum104 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum104 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum104 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum105 ∈ Elkies28.K28C233.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum105 ∈ Elkies28.K28T00N029.rawData := by
        rw [Elkies28.K28T00N029.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum105 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨46722, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 141445) =
      [(46720, 2), (46721, 2), (46722, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
