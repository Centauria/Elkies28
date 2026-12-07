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
/-- Fully split scalar CSR row 139546, above 421123. -/
theorem row_139546 : ordinaryPi (FullData.A.row (139546 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 421123) := ⟨Elkies28.K28Q044.datum366.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139546 : Fin 149155) 421123
    Elkies28.K28Q044.datum366.translatedRoot Elkies28.K28Q044.datum367.translatedRoot Elkies28.K28Q044.datum368.translatedRoot
    Elkies28.K28Q044.datum366.exponent Elkies28.K28Q044.datum367.exponent Elkies28.K28Q044.datum368.exponent
    Elkies28.K28Q044.datum366.root Elkies28.K28Q044.datum367.root Elkies28.K28Q044.datum368.root
    35383 35384 35385
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum366 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum366 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum366 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35383, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum367 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum367 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum367 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum368 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum368 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum368 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35385, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139546) =
      [(35383, 2), (35384, 2), (35385, 2)])

/-- Fully split scalar CSR row 139547, above 421163. -/
theorem row_139547 : ordinaryPi (FullData.A.row (139547 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 421163) := ⟨Elkies28.K28Q044.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139547 : Fin 149155) 421163
    Elkies28.K28Q044.datum371.translatedRoot Elkies28.K28Q044.datum372.translatedRoot Elkies28.K28Q044.datum373.translatedRoot
    Elkies28.K28Q044.datum371.exponent Elkies28.K28Q044.datum372.exponent Elkies28.K28Q044.datum373.exponent
    Elkies28.K28Q044.datum371.root Elkies28.K28Q044.datum372.root Elkies28.K28Q044.datum373.root
    35388 35389 35390
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum371 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum371 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum371 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35388, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum372 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum372 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum372 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum373 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum373 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum373 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35390, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139547) =
      [(35388, 2), (35389, 2), (35390, 2)])

/-- Fully split scalar CSR row 139548, above 421339. -/
theorem row_139548 : ordinaryPi (FullData.A.row (139548 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 421339) := ⟨Elkies28.K28Q044.datum379.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139548 : Fin 149155) 421339
    Elkies28.K28Q044.datum379.translatedRoot Elkies28.K28Q044.datum380.translatedRoot Elkies28.K28Q044.datum381.translatedRoot
    Elkies28.K28Q044.datum379.exponent Elkies28.K28Q044.datum380.exponent Elkies28.K28Q044.datum381.exponent
    Elkies28.K28Q044.datum379.root Elkies28.K28Q044.datum380.root Elkies28.K28Q044.datum381.root
    35396 35397 35398
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum379 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum379 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum379 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum380 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum380 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum380 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum381 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum381 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum381 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35398, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139548) =
      [(35396, 2), (35397, 2), (35398, 2)])

/-- Fully split scalar CSR row 139549, above 421397. -/
theorem row_139549 : ordinaryPi (FullData.A.row (139549 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 421397) := ⟨Elkies28.K28Q044.datum383.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139549 : Fin 149155) 421397
    Elkies28.K28Q044.datum383.translatedRoot Elkies28.K28Q044.datum384.translatedRoot Elkies28.K28Q044.datum385.translatedRoot
    Elkies28.K28Q044.datum383.exponent Elkies28.K28Q044.datum384.exponent Elkies28.K28Q044.datum385.exponent
    Elkies28.K28Q044.datum383.root Elkies28.K28Q044.datum384.root Elkies28.K28Q044.datum385.root
    35400 35401 35402
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum383 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum383 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum383 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum384 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum384 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum384 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum385 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum385 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum385 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35402, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139549) =
      [(35400, 2), (35401, 2), (35402, 2)])

/-- Fully split scalar CSR row 139550, above 421459. -/
theorem row_139550 : ordinaryPi (FullData.A.row (139550 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 421459) := ⟨Elkies28.K28Q044.datum390.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139550 : Fin 149155) 421459
    Elkies28.K28Q044.datum390.translatedRoot Elkies28.K28Q044.datum391.translatedRoot Elkies28.K28Q044.datum392.translatedRoot
    Elkies28.K28Q044.datum390.exponent Elkies28.K28Q044.datum391.exponent Elkies28.K28Q044.datum392.exponent
    Elkies28.K28Q044.datum390.root Elkies28.K28Q044.datum391.root Elkies28.K28Q044.datum392.root
    35407 35408 35409
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum390 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum390 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum390 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum391 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum391 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum391 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum392 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum392 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum392 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35409, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139550) =
      [(35407, 2), (35408, 2), (35409, 2)])

/-- Fully split scalar CSR row 139551, above 421469. -/
theorem row_139551 : ordinaryPi (FullData.A.row (139551 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 421469) := ⟨Elkies28.K28Q044.datum393.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139551 : Fin 149155) 421469
    Elkies28.K28Q044.datum393.translatedRoot Elkies28.K28Q044.datum394.translatedRoot Elkies28.K28Q044.datum395.translatedRoot
    Elkies28.K28Q044.datum393.exponent Elkies28.K28Q044.datum394.exponent Elkies28.K28Q044.datum395.exponent
    Elkies28.K28Q044.datum393.root Elkies28.K28Q044.datum394.root Elkies28.K28Q044.datum395.root
    35410 35411 35412
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum393 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum393 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum393 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum394 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum394 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum394 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum395 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum395 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum395 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35412, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139551) =
      [(35410, 2), (35411, 2), (35412, 2)])

/-- Fully split scalar CSR row 139552, above 421493. -/
theorem row_139552 : ordinaryPi (FullData.A.row (139552 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 421493) := ⟨Elkies28.K28Q044.datum397.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139552 : Fin 149155) 421493
    Elkies28.K28Q044.datum397.translatedRoot Elkies28.K28Q044.datum398.translatedRoot Elkies28.K28Q044.datum399.translatedRoot
    Elkies28.K28Q044.datum397.exponent Elkies28.K28Q044.datum398.exponent Elkies28.K28Q044.datum399.exponent
    Elkies28.K28Q044.datum397.root Elkies28.K28Q044.datum398.root Elkies28.K28Q044.datum399.root
    35414 35415 35416
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum397 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum397 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum397 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum398 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum398 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum398 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum399 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum399 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum399 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35416, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139552) =
      [(35414, 2), (35415, 2), (35416, 2)])

/-- Fully split scalar CSR row 139553, above 421609. -/
theorem row_139553 : ordinaryPi (FullData.A.row (139553 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 421609) := ⟨Elkies28.K28Q045.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139553 : Fin 149155) 421609
    Elkies28.K28Q045.datum001.translatedRoot Elkies28.K28Q045.datum002.translatedRoot Elkies28.K28Q045.datum003.translatedRoot
    Elkies28.K28Q045.datum001.exponent Elkies28.K28Q045.datum002.exponent Elkies28.K28Q045.datum003.exponent
    Elkies28.K28Q045.datum001.root Elkies28.K28Q045.datum002.root Elkies28.K28Q045.datum003.root
    35418 35419 35420
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum001 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum001 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum001 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum002 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum002 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum002 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum003 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum003 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum003 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35420, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139553) =
      [(35418, 2), (35419, 2), (35420, 2)])

/-- Fully split scalar CSR row 139554, above 421699. -/
theorem row_139554 : ordinaryPi (FullData.A.row (139554 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 421699) := ⟨Elkies28.K28Q045.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139554 : Fin 149155) 421699
    Elkies28.K28Q045.datum009.translatedRoot Elkies28.K28Q045.datum010.translatedRoot Elkies28.K28Q045.datum011.translatedRoot
    Elkies28.K28Q045.datum009.exponent Elkies28.K28Q045.datum010.exponent Elkies28.K28Q045.datum011.exponent
    Elkies28.K28Q045.datum009.root Elkies28.K28Q045.datum010.root Elkies28.K28Q045.datum011.root
    35426 35427 35428
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum009 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum009 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum009 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum010 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum010 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum010 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum011 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum011 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum011 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35428, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139554) =
      [(35426, 2), (35427, 2), (35428, 2)])

/-- Fully split scalar CSR row 139555, above 421703. -/
theorem row_139555 : ordinaryPi (FullData.A.row (139555 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 421703) := ⟨Elkies28.K28Q045.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139555 : Fin 149155) 421703
    Elkies28.K28Q045.datum012.translatedRoot Elkies28.K28Q045.datum013.translatedRoot Elkies28.K28Q045.datum014.translatedRoot
    Elkies28.K28Q045.datum012.exponent Elkies28.K28Q045.datum013.exponent Elkies28.K28Q045.datum014.exponent
    Elkies28.K28Q045.datum012.root Elkies28.K28Q045.datum013.root Elkies28.K28Q045.datum014.root
    35429 35430 35431
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum012 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum012 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum012 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum013 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum013 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum013 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum014 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum014 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum014 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35431, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139555) =
      [(35429, 2), (35430, 2), (35431, 2)])

/-- Fully split scalar CSR row 139556, above 421711. -/
theorem row_139556 : ordinaryPi (FullData.A.row (139556 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 421711) := ⟨Elkies28.K28Q045.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139556 : Fin 149155) 421711
    Elkies28.K28Q045.datum016.translatedRoot Elkies28.K28Q045.datum017.translatedRoot Elkies28.K28Q045.datum018.translatedRoot
    Elkies28.K28Q045.datum016.exponent Elkies28.K28Q045.datum017.exponent Elkies28.K28Q045.datum018.exponent
    Elkies28.K28Q045.datum016.root Elkies28.K28Q045.datum017.root Elkies28.K28Q045.datum018.root
    35433 35434 35435
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum016 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum016 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum016 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35433, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum017 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum017 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum017 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35434, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum018 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum018 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum018 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35435, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139556) =
      [(35433, 2), (35434, 2), (35435, 2)])

/-- Fully split scalar CSR row 139557, above 421717. -/
theorem row_139557 : ordinaryPi (FullData.A.row (139557 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 421717) := ⟨Elkies28.K28Q045.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139557 : Fin 149155) 421717
    Elkies28.K28Q045.datum019.translatedRoot Elkies28.K28Q045.datum020.translatedRoot Elkies28.K28Q045.datum021.translatedRoot
    Elkies28.K28Q045.datum019.exponent Elkies28.K28Q045.datum020.exponent Elkies28.K28Q045.datum021.exponent
    Elkies28.K28Q045.datum019.root Elkies28.K28Q045.datum020.root Elkies28.K28Q045.datum021.root
    35436 35437 35438
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum019 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum019 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum019 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum020 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum020 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum020 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum021 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum021 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum021 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35438, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139557) =
      [(35436, 2), (35437, 2), (35438, 2)])

/-- Fully split scalar CSR row 139558, above 421987. -/
theorem row_139558 : ordinaryPi (FullData.A.row (139558 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 421987) := ⟨Elkies28.K28Q045.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139558 : Fin 149155) 421987
    Elkies28.K28Q045.datum031.translatedRoot Elkies28.K28Q045.datum032.translatedRoot Elkies28.K28Q045.datum033.translatedRoot
    Elkies28.K28Q045.datum031.exponent Elkies28.K28Q045.datum032.exponent Elkies28.K28Q045.datum033.exponent
    Elkies28.K28Q045.datum031.root Elkies28.K28Q045.datum032.root Elkies28.K28Q045.datum033.root
    35448 35449 35450
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum031 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum031 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum031 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum032 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum032 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum032 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum033 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum033 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum033 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35450, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139558) =
      [(35448, 2), (35449, 2), (35450, 2)])

/-- Fully split scalar CSR row 139559, above 422069. -/
theorem row_139559 : ordinaryPi (FullData.A.row (139559 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 422069) := ⟨Elkies28.K28Q045.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139559 : Fin 149155) 422069
    Elkies28.K28Q045.datum038.translatedRoot Elkies28.K28Q045.datum039.translatedRoot Elkies28.K28Q045.datum040.translatedRoot
    Elkies28.K28Q045.datum038.exponent Elkies28.K28Q045.datum039.exponent Elkies28.K28Q045.datum040.exponent
    Elkies28.K28Q045.datum038.root Elkies28.K28Q045.datum039.root Elkies28.K28Q045.datum040.root
    35455 35456 35457
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum038 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum038 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum038 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum039 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum039 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum039 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum040 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum040 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum040 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35457, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139559) =
      [(35455, 2), (35456, 2), (35457, 2)])

/-- Fully split scalar CSR row 139560, above 422137. -/
theorem row_139560 : ordinaryPi (FullData.A.row (139560 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 422137) := ⟨Elkies28.K28Q045.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139560 : Fin 149155) 422137
    Elkies28.K28Q045.datum046.translatedRoot Elkies28.K28Q045.datum047.translatedRoot Elkies28.K28Q045.datum048.translatedRoot
    Elkies28.K28Q045.datum046.exponent Elkies28.K28Q045.datum047.exponent Elkies28.K28Q045.datum048.exponent
    Elkies28.K28Q045.datum046.root Elkies28.K28Q045.datum047.root Elkies28.K28Q045.datum048.root
    35463 35464 35465
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum046 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum046 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum046 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum047 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum047 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum047 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum048 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum048 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum048 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35465, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139560) =
      [(35463, 2), (35464, 2), (35465, 2)])

/-- Fully split scalar CSR row 139561, above 422209. -/
theorem row_139561 : ordinaryPi (FullData.A.row (139561 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 422209) := ⟨Elkies28.K28Q045.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139561 : Fin 149155) 422209
    Elkies28.K28Q045.datum050.translatedRoot Elkies28.K28Q045.datum051.translatedRoot Elkies28.K28Q045.datum052.translatedRoot
    Elkies28.K28Q045.datum050.exponent Elkies28.K28Q045.datum051.exponent Elkies28.K28Q045.datum052.exponent
    Elkies28.K28Q045.datum050.root Elkies28.K28Q045.datum051.root Elkies28.K28Q045.datum052.root
    35467 35468 35469
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum050 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum050 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum050 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum051 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum051 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum051 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum052 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum052 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum052 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35469, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139561) =
      [(35467, 2), (35468, 2), (35469, 2)])

/-- Fully split scalar CSR row 139562, above 422239. -/
theorem row_139562 : ordinaryPi (FullData.A.row (139562 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 422239) := ⟨Elkies28.K28Q045.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139562 : Fin 149155) 422239
    Elkies28.K28Q045.datum054.translatedRoot Elkies28.K28Q045.datum055.translatedRoot Elkies28.K28Q045.datum056.translatedRoot
    Elkies28.K28Q045.datum054.exponent Elkies28.K28Q045.datum055.exponent Elkies28.K28Q045.datum056.exponent
    Elkies28.K28Q045.datum054.root Elkies28.K28Q045.datum055.root Elkies28.K28Q045.datum056.root
    35471 35472 35473
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum054 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum054 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum054 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum055 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum055 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum055 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum056 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum056 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum056 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35473, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139562) =
      [(35471, 2), (35472, 2), (35473, 2)])

/-- Fully split scalar CSR row 139563, above 422243. -/
theorem row_139563 : ordinaryPi (FullData.A.row (139563 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 422243) := ⟨Elkies28.K28Q045.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139563 : Fin 149155) 422243
    Elkies28.K28Q045.datum057.translatedRoot Elkies28.K28Q045.datum058.translatedRoot Elkies28.K28Q045.datum059.translatedRoot
    Elkies28.K28Q045.datum057.exponent Elkies28.K28Q045.datum058.exponent Elkies28.K28Q045.datum059.exponent
    Elkies28.K28Q045.datum057.root Elkies28.K28Q045.datum058.root Elkies28.K28Q045.datum059.root
    35474 35475 35476
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum057 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum057 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum057 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum058 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum058 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum058 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum059 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum059 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum059 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35476, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139563) =
      [(35474, 2), (35475, 2), (35476, 2)])

/-- Fully split scalar CSR row 139564, above 422249. -/
theorem row_139564 : ordinaryPi (FullData.A.row (139564 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 422249) := ⟨Elkies28.K28Q045.datum060.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139564 : Fin 149155) 422249
    Elkies28.K28Q045.datum060.translatedRoot Elkies28.K28Q045.datum061.translatedRoot Elkies28.K28Q045.datum062.translatedRoot
    Elkies28.K28Q045.datum060.exponent Elkies28.K28Q045.datum061.exponent Elkies28.K28Q045.datum062.exponent
    Elkies28.K28Q045.datum060.root Elkies28.K28Q045.datum061.root Elkies28.K28Q045.datum062.root
    35477 35478 35479
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum060 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum060 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum060 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35477, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum061 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum061 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum061 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum062 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum062 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum062 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35479, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139564) =
      [(35477, 2), (35478, 2), (35479, 2)])

/-- Fully split scalar CSR row 139565, above 422287. -/
theorem row_139565 : ordinaryPi (FullData.A.row (139565 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 422287) := ⟨Elkies28.K28Q045.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139565 : Fin 149155) 422287
    Elkies28.K28Q045.datum064.translatedRoot Elkies28.K28Q045.datum065.translatedRoot Elkies28.K28Q045.datum066.translatedRoot
    Elkies28.K28Q045.datum064.exponent Elkies28.K28Q045.datum065.exponent Elkies28.K28Q045.datum066.exponent
    Elkies28.K28Q045.datum064.root Elkies28.K28Q045.datum065.root Elkies28.K28Q045.datum066.root
    35481 35482 35483
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum064 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum064 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum064 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum065 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum065 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum065 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum066 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum066 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum066 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35483, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139565) =
      [(35481, 2), (35482, 2), (35483, 2)])

/-- Fully split scalar CSR row 139566, above 422321. -/
theorem row_139566 : ordinaryPi (FullData.A.row (139566 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 422321) := ⟨Elkies28.K28Q045.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139566 : Fin 149155) 422321
    Elkies28.K28Q045.datum068.translatedRoot Elkies28.K28Q045.datum069.translatedRoot Elkies28.K28Q045.datum070.translatedRoot
    Elkies28.K28Q045.datum068.exponent Elkies28.K28Q045.datum069.exponent Elkies28.K28Q045.datum070.exponent
    Elkies28.K28Q045.datum068.root Elkies28.K28Q045.datum069.root Elkies28.K28Q045.datum070.root
    35485 35486 35487
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum068 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum068 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum068 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum069 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum069 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum069 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum070 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum070 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum070 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35487, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139566) =
      [(35485, 2), (35486, 2), (35487, 2)])

/-- Fully split scalar CSR row 139567, above 422353. -/
theorem row_139567 : ordinaryPi (FullData.A.row (139567 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 422353) := ⟨Elkies28.K28Q045.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139567 : Fin 149155) 422353
    Elkies28.K28Q045.datum072.translatedRoot Elkies28.K28Q045.datum073.translatedRoot Elkies28.K28Q045.datum074.translatedRoot
    Elkies28.K28Q045.datum072.exponent Elkies28.K28Q045.datum073.exponent Elkies28.K28Q045.datum074.exponent
    Elkies28.K28Q045.datum072.root Elkies28.K28Q045.datum073.root Elkies28.K28Q045.datum074.root
    35489 35490 35491
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum072 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum072 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum072 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum073 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum073 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum073 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35490, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum074 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum074 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum074 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35491, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139567) =
      [(35489, 2), (35490, 2), (35491, 2)])

/-- Fully split scalar CSR row 139568, above 422453. -/
theorem row_139568 : ordinaryPi (FullData.A.row (139568 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 422453) := ⟨Elkies28.K28Q045.datum077.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139568 : Fin 149155) 422453
    Elkies28.K28Q045.datum077.translatedRoot Elkies28.K28Q045.datum078.translatedRoot Elkies28.K28Q045.datum079.translatedRoot
    Elkies28.K28Q045.datum077.exponent Elkies28.K28Q045.datum078.exponent Elkies28.K28Q045.datum079.exponent
    Elkies28.K28Q045.datum077.root Elkies28.K28Q045.datum078.root Elkies28.K28Q045.datum079.root
    35494 35495 35496
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum077 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum077 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum077 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum078 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum078 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum078 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum079 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum079 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum079 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35496, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139568) =
      [(35494, 2), (35495, 2), (35496, 2)])

/-- Fully split scalar CSR row 139569, above 422549. -/
theorem row_139569 : ordinaryPi (FullData.A.row (139569 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 422549) := ⟨Elkies28.K28Q045.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139569 : Fin 149155) 422549
    Elkies28.K28Q045.datum082.translatedRoot Elkies28.K28Q045.datum083.translatedRoot Elkies28.K28Q045.datum084.translatedRoot
    Elkies28.K28Q045.datum082.exponent Elkies28.K28Q045.datum083.exponent Elkies28.K28Q045.datum084.exponent
    Elkies28.K28Q045.datum082.root Elkies28.K28Q045.datum083.root Elkies28.K28Q045.datum084.root
    35499 35500 35501
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum082 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum082 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum082 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum083 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum083 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum083 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum084 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum084 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum084 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35501, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139569) =
      [(35499, 2), (35500, 2), (35501, 2)])

/-- Fully split scalar CSR row 139570, above 422551. -/
theorem row_139570 : ordinaryPi (FullData.A.row (139570 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 422551) := ⟨Elkies28.K28Q045.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139570 : Fin 149155) 422551
    Elkies28.K28Q045.datum085.translatedRoot Elkies28.K28Q045.datum086.translatedRoot Elkies28.K28Q045.datum087.translatedRoot
    Elkies28.K28Q045.datum085.exponent Elkies28.K28Q045.datum086.exponent Elkies28.K28Q045.datum087.exponent
    Elkies28.K28Q045.datum085.root Elkies28.K28Q045.datum086.root Elkies28.K28Q045.datum087.root
    35502 35503 35504
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum085 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum085 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum085 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum086 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum086 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum086 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum087 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum087 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum087 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35504, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139570) =
      [(35502, 2), (35503, 2), (35504, 2)])

/-- Fully split scalar CSR row 139571, above 422711. -/
theorem row_139571 : ordinaryPi (FullData.A.row (139571 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 422711) := ⟨Elkies28.K28Q045.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139571 : Fin 149155) 422711
    Elkies28.K28Q045.datum096.translatedRoot Elkies28.K28Q045.datum097.translatedRoot Elkies28.K28Q045.datum098.translatedRoot
    Elkies28.K28Q045.datum096.exponent Elkies28.K28Q045.datum097.exponent Elkies28.K28Q045.datum098.exponent
    Elkies28.K28Q045.datum096.root Elkies28.K28Q045.datum097.root Elkies28.K28Q045.datum098.root
    35513 35514 35515
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum096 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum096 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum096 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum097 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum097 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum097 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum098 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum098 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum098 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35515, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139571) =
      [(35513, 2), (35514, 2), (35515, 2)])

/-- Fully split scalar CSR row 139572, above 422749. -/
theorem row_139572 : ordinaryPi (FullData.A.row (139572 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 422749) := ⟨Elkies28.K28Q045.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139572 : Fin 149155) 422749
    Elkies28.K28Q045.datum099.translatedRoot Elkies28.K28Q045.datum100.translatedRoot Elkies28.K28Q045.datum101.translatedRoot
    Elkies28.K28Q045.datum099.exponent Elkies28.K28Q045.datum100.exponent Elkies28.K28Q045.datum101.exponent
    Elkies28.K28Q045.datum099.root Elkies28.K28Q045.datum100.root Elkies28.K28Q045.datum101.root
    35516 35517 35518
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum099 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum099 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum099 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum100 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum100 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum100 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum101 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum101 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum101 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35518, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139572) =
      [(35516, 2), (35517, 2), (35518, 2)])

/-- Fully split scalar CSR row 139573, above 422759. -/
theorem row_139573 : ordinaryPi (FullData.A.row (139573 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 422759) := ⟨Elkies28.K28Q045.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139573 : Fin 149155) 422759
    Elkies28.K28Q045.datum102.translatedRoot Elkies28.K28Q045.datum103.translatedRoot Elkies28.K28Q045.datum104.translatedRoot
    Elkies28.K28Q045.datum102.exponent Elkies28.K28Q045.datum103.exponent Elkies28.K28Q045.datum104.exponent
    Elkies28.K28Q045.datum102.root Elkies28.K28Q045.datum103.root Elkies28.K28Q045.datum104.root
    35519 35520 35521
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum102 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum102 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum102 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35519, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum103 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum103 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum103 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum104 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum104 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum104 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35521, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139573) =
      [(35519, 2), (35520, 2), (35521, 2)])

/-- Fully split scalar CSR row 139574, above 422879. -/
theorem row_139574 : ordinaryPi (FullData.A.row (139574 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 422879) := ⟨Elkies28.K28Q045.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139574 : Fin 149155) 422879
    Elkies28.K28Q045.datum113.translatedRoot Elkies28.K28Q045.datum114.translatedRoot Elkies28.K28Q045.datum115.translatedRoot
    Elkies28.K28Q045.datum113.exponent Elkies28.K28Q045.datum114.exponent Elkies28.K28Q045.datum115.exponent
    Elkies28.K28Q045.datum113.root Elkies28.K28Q045.datum114.root Elkies28.K28Q045.datum115.root
    35530 35531 35532
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum113 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum113 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum113 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum114 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum114 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum114 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum115 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum115 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum115 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35532, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139574) =
      [(35530, 2), (35531, 2), (35532, 2)])

/-- Fully split scalar CSR row 139575, above 422927. -/
theorem row_139575 : ordinaryPi (FullData.A.row (139575 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 422927) := ⟨Elkies28.K28Q045.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139575 : Fin 149155) 422927
    Elkies28.K28Q045.datum118.translatedRoot Elkies28.K28Q045.datum119.translatedRoot Elkies28.K28Q045.datum120.translatedRoot
    Elkies28.K28Q045.datum118.exponent Elkies28.K28Q045.datum119.exponent Elkies28.K28Q045.datum120.exponent
    Elkies28.K28Q045.datum118.root Elkies28.K28Q045.datum119.root Elkies28.K28Q045.datum120.root
    35535 35536 35537
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum118 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum118 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum118 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum119 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum119 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum119 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum120 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum120 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum120 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35537, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139575) =
      [(35535, 2), (35536, 2), (35537, 2)])

/-- Fully split scalar CSR row 139576, above 423109. -/
theorem row_139576 : ordinaryPi (FullData.A.row (139576 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 423109) := ⟨Elkies28.K28Q045.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139576 : Fin 149155) 423109
    Elkies28.K28Q045.datum132.translatedRoot Elkies28.K28Q045.datum133.translatedRoot Elkies28.K28Q045.datum134.translatedRoot
    Elkies28.K28Q045.datum132.exponent Elkies28.K28Q045.datum133.exponent Elkies28.K28Q045.datum134.exponent
    Elkies28.K28Q045.datum132.root Elkies28.K28Q045.datum133.root Elkies28.K28Q045.datum134.root
    35549 35550 35551
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum132 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum132 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum132 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum133 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum133 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum133 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum134 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum134 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum134 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35551, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139576) =
      [(35549, 2), (35550, 2), (35551, 2)])

/-- Fully split scalar CSR row 139577, above 423127. -/
theorem row_139577 : ordinaryPi (FullData.A.row (139577 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 423127) := ⟨Elkies28.K28Q045.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139577 : Fin 149155) 423127
    Elkies28.K28Q045.datum135.translatedRoot Elkies28.K28Q045.datum136.translatedRoot Elkies28.K28Q045.datum137.translatedRoot
    Elkies28.K28Q045.datum135.exponent Elkies28.K28Q045.datum136.exponent Elkies28.K28Q045.datum137.exponent
    Elkies28.K28Q045.datum135.root Elkies28.K28Q045.datum136.root Elkies28.K28Q045.datum137.root
    35552 35553 35554
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum135 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum135 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum135 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum136 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum136 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum136 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum137 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum137 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum137 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35554, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139577) =
      [(35552, 2), (35553, 2), (35554, 2)])

/-- Fully split scalar CSR row 139578, above 423179. -/
theorem row_139578 : ordinaryPi (FullData.A.row (139578 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 423179) := ⟨Elkies28.K28Q045.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139578 : Fin 149155) 423179
    Elkies28.K28Q045.datum139.translatedRoot Elkies28.K28Q045.datum140.translatedRoot Elkies28.K28Q045.datum141.translatedRoot
    Elkies28.K28Q045.datum139.exponent Elkies28.K28Q045.datum140.exponent Elkies28.K28Q045.datum141.exponent
    Elkies28.K28Q045.datum139.root Elkies28.K28Q045.datum140.root Elkies28.K28Q045.datum141.root
    35556 35557 35558
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum139 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum139 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum139 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum140 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum140 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum140 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum141 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum141 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum141 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35558, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139578) =
      [(35556, 2), (35557, 2), (35558, 2)])

/-- Fully split scalar CSR row 139579, above 423191. -/
theorem row_139579 : ordinaryPi (FullData.A.row (139579 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 423191) := ⟨Elkies28.K28Q045.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139579 : Fin 149155) 423191
    Elkies28.K28Q045.datum142.translatedRoot Elkies28.K28Q045.datum143.translatedRoot Elkies28.K28Q045.datum144.translatedRoot
    Elkies28.K28Q045.datum142.exponent Elkies28.K28Q045.datum143.exponent Elkies28.K28Q045.datum144.exponent
    Elkies28.K28Q045.datum142.root Elkies28.K28Q045.datum143.root Elkies28.K28Q045.datum144.root
    35559 35560 35561
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum142 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum142 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum142 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum143 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum143 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum143 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum144 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum144 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum144 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35561, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139579) =
      [(35559, 2), (35560, 2), (35561, 2)])

/-- Fully split scalar CSR row 139580, above 423209. -/
theorem row_139580 : ordinaryPi (FullData.A.row (139580 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 423209) := ⟨Elkies28.K28Q045.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139580 : Fin 149155) 423209
    Elkies28.K28Q045.datum145.translatedRoot Elkies28.K28Q045.datum146.translatedRoot Elkies28.K28Q045.datum147.translatedRoot
    Elkies28.K28Q045.datum145.exponent Elkies28.K28Q045.datum146.exponent Elkies28.K28Q045.datum147.exponent
    Elkies28.K28Q045.datum145.root Elkies28.K28Q045.datum146.root Elkies28.K28Q045.datum147.root
    35562 35563 35564
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum145 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum145 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum145 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum146 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum146 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum146 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum147 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum147 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum147 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35564, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139580) =
      [(35562, 2), (35563, 2), (35564, 2)])

/-- Fully split scalar CSR row 139581, above 423221. -/
theorem row_139581 : ordinaryPi (FullData.A.row (139581 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 423221) := ⟨Elkies28.K28Q045.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139581 : Fin 149155) 423221
    Elkies28.K28Q045.datum148.translatedRoot Elkies28.K28Q045.datum149.translatedRoot Elkies28.K28Q045.datum150.translatedRoot
    Elkies28.K28Q045.datum148.exponent Elkies28.K28Q045.datum149.exponent Elkies28.K28Q045.datum150.exponent
    Elkies28.K28Q045.datum148.root Elkies28.K28Q045.datum149.root Elkies28.K28Q045.datum150.root
    35565 35566 35567
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum148 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum148 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum148 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum149 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum149 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum149 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum150 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum150 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum150 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35567, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139581) =
      [(35565, 2), (35566, 2), (35567, 2)])

/-- Fully split scalar CSR row 139582, above 423341. -/
theorem row_139582 : ordinaryPi (FullData.A.row (139582 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 423341) := ⟨Elkies28.K28Q045.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139582 : Fin 149155) 423341
    Elkies28.K28Q045.datum158.translatedRoot Elkies28.K28Q045.datum159.translatedRoot Elkies28.K28Q045.datum160.translatedRoot
    Elkies28.K28Q045.datum158.exponent Elkies28.K28Q045.datum159.exponent Elkies28.K28Q045.datum160.exponent
    Elkies28.K28Q045.datum158.root Elkies28.K28Q045.datum159.root Elkies28.K28Q045.datum160.root
    35575 35576 35577
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum158 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum158 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum158 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum159 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum159 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum159 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum160 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum160 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum160 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35577, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139582) =
      [(35575, 2), (35576, 2), (35577, 2)])

/-- Fully split scalar CSR row 139583, above 423461. -/
theorem row_139583 : ordinaryPi (FullData.A.row (139583 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 423461) := ⟨Elkies28.K28Q045.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139583 : Fin 149155) 423461
    Elkies28.K28Q045.datum165.translatedRoot Elkies28.K28Q045.datum166.translatedRoot Elkies28.K28Q045.datum167.translatedRoot
    Elkies28.K28Q045.datum165.exponent Elkies28.K28Q045.datum166.exponent Elkies28.K28Q045.datum167.exponent
    Elkies28.K28Q045.datum165.root Elkies28.K28Q045.datum166.root Elkies28.K28Q045.datum167.root
    35582 35583 35584
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum165 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum165 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum165 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum166 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum166 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum166 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum167 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum167 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum167 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35584, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139583) =
      [(35582, 2), (35583, 2), (35584, 2)])

/-- Fully split scalar CSR row 139584, above 423547. -/
theorem row_139584 : ordinaryPi (FullData.A.row (139584 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 423547) := ⟨Elkies28.K28Q045.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139584 : Fin 149155) 423547
    Elkies28.K28Q045.datum172.translatedRoot Elkies28.K28Q045.datum173.translatedRoot Elkies28.K28Q045.datum174.translatedRoot
    Elkies28.K28Q045.datum172.exponent Elkies28.K28Q045.datum173.exponent Elkies28.K28Q045.datum174.exponent
    Elkies28.K28Q045.datum172.root Elkies28.K28Q045.datum173.root Elkies28.K28Q045.datum174.root
    35589 35590 35591
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum172 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum172 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum172 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum173 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum173 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum173 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum174 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum174 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum174 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35591, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139584) =
      [(35589, 2), (35590, 2), (35591, 2)])

/-- Fully split scalar CSR row 139585, above 423559. -/
theorem row_139585 : ordinaryPi (FullData.A.row (139585 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 423559) := ⟨Elkies28.K28Q045.datum175.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139585 : Fin 149155) 423559
    Elkies28.K28Q045.datum175.translatedRoot Elkies28.K28Q045.datum176.translatedRoot Elkies28.K28Q045.datum177.translatedRoot
    Elkies28.K28Q045.datum175.exponent Elkies28.K28Q045.datum176.exponent Elkies28.K28Q045.datum177.exponent
    Elkies28.K28Q045.datum175.root Elkies28.K28Q045.datum176.root Elkies28.K28Q045.datum177.root
    35592 35593 35594
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum175 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum175 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum175 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum176 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum176 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum176 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum177 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum177 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum177 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35594, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139585) =
      [(35592, 2), (35593, 2), (35594, 2)])

/-- Fully split scalar CSR row 139586, above 423601. -/
theorem row_139586 : ordinaryPi (FullData.A.row (139586 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 423601) := ⟨Elkies28.K28Q045.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139586 : Fin 149155) 423601
    Elkies28.K28Q045.datum179.translatedRoot Elkies28.K28Q045.datum180.translatedRoot Elkies28.K28Q045.datum181.translatedRoot
    Elkies28.K28Q045.datum179.exponent Elkies28.K28Q045.datum180.exponent Elkies28.K28Q045.datum181.exponent
    Elkies28.K28Q045.datum179.root Elkies28.K28Q045.datum180.root Elkies28.K28Q045.datum181.root
    35596 35597 35598
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum179 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum179 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum179 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum180 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum180 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum180 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum181 ∈ Elkies28.K28C177.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum181 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum181 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35598, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139586) =
      [(35596, 2), (35597, 2), (35598, 2)])

/-- Fully split scalar CSR row 139587, above 423853. -/
theorem row_139587 : ordinaryPi (FullData.A.row (139587 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 423853) := ⟨Elkies28.K28Q045.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139587 : Fin 149155) 423853
    Elkies28.K28Q045.datum190.translatedRoot Elkies28.K28Q045.datum191.translatedRoot Elkies28.K28Q045.datum192.translatedRoot
    Elkies28.K28Q045.datum190.exponent Elkies28.K28Q045.datum191.exponent Elkies28.K28Q045.datum192.exponent
    Elkies28.K28Q045.datum190.root Elkies28.K28Q045.datum191.root Elkies28.K28Q045.datum192.root
    35607 35608 35609
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum190 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum190 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum190 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35607, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum191 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum191 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum191 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum192 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum192 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum192 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35609, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139587) =
      [(35607, 2), (35608, 2), (35609, 2)])

/-- Fully split scalar CSR row 139588, above 423869. -/
theorem row_139588 : ordinaryPi (FullData.A.row (139588 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 423869) := ⟨Elkies28.K28Q045.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139588 : Fin 149155) 423869
    Elkies28.K28Q045.datum193.translatedRoot Elkies28.K28Q045.datum194.translatedRoot Elkies28.K28Q045.datum195.translatedRoot
    Elkies28.K28Q045.datum193.exponent Elkies28.K28Q045.datum194.exponent Elkies28.K28Q045.datum195.exponent
    Elkies28.K28Q045.datum193.root Elkies28.K28Q045.datum194.root Elkies28.K28Q045.datum195.root
    35610 35611 35612
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum193 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum193 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum193 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35610, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum194 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum194 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum194 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35611, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum195 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum195 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum195 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35612, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139588) =
      [(35610, 2), (35611, 2), (35612, 2)])

/-- Fully split scalar CSR row 139589, above 423887. -/
theorem row_139589 : ordinaryPi (FullData.A.row (139589 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 423887) := ⟨Elkies28.K28Q045.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139589 : Fin 149155) 423887
    Elkies28.K28Q045.datum197.translatedRoot Elkies28.K28Q045.datum198.translatedRoot Elkies28.K28Q045.datum199.translatedRoot
    Elkies28.K28Q045.datum197.exponent Elkies28.K28Q045.datum198.exponent Elkies28.K28Q045.datum199.exponent
    Elkies28.K28Q045.datum197.root Elkies28.K28Q045.datum198.root Elkies28.K28Q045.datum199.root
    35614 35615 35616
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum197 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum197 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum197 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum198 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum198 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum198 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum199 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum199 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum199 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35616, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139589) =
      [(35614, 2), (35615, 2), (35616, 2)])

/-- Fully split scalar CSR row 139590, above 423961. -/
theorem row_139590 : ordinaryPi (FullData.A.row (139590 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 423961) := ⟨Elkies28.K28Q045.datum201.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139590 : Fin 149155) 423961
    Elkies28.K28Q045.datum201.translatedRoot Elkies28.K28Q045.datum202.translatedRoot Elkies28.K28Q045.datum203.translatedRoot
    Elkies28.K28Q045.datum201.exponent Elkies28.K28Q045.datum202.exponent Elkies28.K28Q045.datum203.exponent
    Elkies28.K28Q045.datum201.root Elkies28.K28Q045.datum202.root Elkies28.K28Q045.datum203.root
    35618 35619 35620
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum201 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum201 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum201 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35618, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum202 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum202 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum202 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum203 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum203 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum203 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35620, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139590) =
      [(35618, 2), (35619, 2), (35620, 2)])

/-- Fully split scalar CSR row 139591, above 423989. -/
theorem row_139591 : ordinaryPi (FullData.A.row (139591 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 423989) := ⟨Elkies28.K28Q045.datum205.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139591 : Fin 149155) 423989
    Elkies28.K28Q045.datum205.translatedRoot Elkies28.K28Q045.datum206.translatedRoot Elkies28.K28Q045.datum207.translatedRoot
    Elkies28.K28Q045.datum205.exponent Elkies28.K28Q045.datum206.exponent Elkies28.K28Q045.datum207.exponent
    Elkies28.K28Q045.datum205.root Elkies28.K28Q045.datum206.root Elkies28.K28Q045.datum207.root
    35622 35623 35624
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum205 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum205 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum205 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum206 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum206 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum206 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum207 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum207 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum207 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35624, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139591) =
      [(35622, 2), (35623, 2), (35624, 2)])

/-- Fully split scalar CSR row 139592, above 424007. -/
theorem row_139592 : ordinaryPi (FullData.A.row (139592 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 424007) := ⟨Elkies28.K28Q045.datum208.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139592 : Fin 149155) 424007
    Elkies28.K28Q045.datum208.translatedRoot Elkies28.K28Q045.datum209.translatedRoot Elkies28.K28Q045.datum210.translatedRoot
    Elkies28.K28Q045.datum208.exponent Elkies28.K28Q045.datum209.exponent Elkies28.K28Q045.datum210.exponent
    Elkies28.K28Q045.datum208.root Elkies28.K28Q045.datum209.root Elkies28.K28Q045.datum210.root
    35625 35626 35627
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum208 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum208 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum208 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum209 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum209 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum209 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35626, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum210 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum210 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum210 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35627, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139592) =
      [(35625, 2), (35626, 2), (35627, 2)])

/-- Fully split scalar CSR row 139593, above 424199. -/
theorem row_139593 : ordinaryPi (FullData.A.row (139593 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 424199) := ⟨Elkies28.K28Q045.datum220.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139593 : Fin 149155) 424199
    Elkies28.K28Q045.datum220.translatedRoot Elkies28.K28Q045.datum221.translatedRoot Elkies28.K28Q045.datum222.translatedRoot
    Elkies28.K28Q045.datum220.exponent Elkies28.K28Q045.datum221.exponent Elkies28.K28Q045.datum222.exponent
    Elkies28.K28Q045.datum220.root Elkies28.K28Q045.datum221.root Elkies28.K28Q045.datum222.root
    35637 35638 35639
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum220 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum220 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum220 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35637, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum221 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum221 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum221 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum222 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum222 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum222 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35639, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139593) =
      [(35637, 2), (35638, 2), (35639, 2)])

/-- Fully split scalar CSR row 139594, above 424243. -/
theorem row_139594 : ordinaryPi (FullData.A.row (139594 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 424243) := ⟨Elkies28.K28Q045.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139594 : Fin 149155) 424243
    Elkies28.K28Q045.datum224.translatedRoot Elkies28.K28Q045.datum225.translatedRoot Elkies28.K28Q045.datum226.translatedRoot
    Elkies28.K28Q045.datum224.exponent Elkies28.K28Q045.datum225.exponent Elkies28.K28Q045.datum226.exponent
    Elkies28.K28Q045.datum224.root Elkies28.K28Q045.datum225.root Elkies28.K28Q045.datum226.root
    35641 35642 35643
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum224 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum224 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum224 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum225 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum225 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum225 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum226 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum226 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum226 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35643, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139594) =
      [(35641, 2), (35642, 2), (35643, 2)])

/-- Fully split scalar CSR row 139595, above 424267. -/
theorem row_139595 : ordinaryPi (FullData.A.row (139595 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 424267) := ⟨Elkies28.K28Q045.datum228.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139595 : Fin 149155) 424267
    Elkies28.K28Q045.datum228.translatedRoot Elkies28.K28Q045.datum229.translatedRoot Elkies28.K28Q045.datum230.translatedRoot
    Elkies28.K28Q045.datum228.exponent Elkies28.K28Q045.datum229.exponent Elkies28.K28Q045.datum230.exponent
    Elkies28.K28Q045.datum228.root Elkies28.K28Q045.datum229.root Elkies28.K28Q045.datum230.root
    35645 35646 35647
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum228 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum228 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum228 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum229 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum229 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum229 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum230 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum230 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum230 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35647, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139595) =
      [(35645, 2), (35646, 2), (35647, 2)])

/-- Fully split scalar CSR row 139596, above 424339. -/
theorem row_139596 : ordinaryPi (FullData.A.row (139596 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 424339) := ⟨Elkies28.K28Q045.datum235.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139596 : Fin 149155) 424339
    Elkies28.K28Q045.datum235.translatedRoot Elkies28.K28Q045.datum236.translatedRoot Elkies28.K28Q045.datum237.translatedRoot
    Elkies28.K28Q045.datum235.exponent Elkies28.K28Q045.datum236.exponent Elkies28.K28Q045.datum237.exponent
    Elkies28.K28Q045.datum235.root Elkies28.K28Q045.datum236.root Elkies28.K28Q045.datum237.root
    35652 35653 35654
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum235 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum235 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum235 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35652, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum236 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum236 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum236 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum237 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum237 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum237 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35654, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139596) =
      [(35652, 2), (35653, 2), (35654, 2)])

/-- Fully split scalar CSR row 139597, above 424471. -/
theorem row_139597 : ordinaryPi (FullData.A.row (139597 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 424471) := ⟨Elkies28.K28Q045.datum243.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139597 : Fin 149155) 424471
    Elkies28.K28Q045.datum243.translatedRoot Elkies28.K28Q045.datum244.translatedRoot Elkies28.K28Q045.datum245.translatedRoot
    Elkies28.K28Q045.datum243.exponent Elkies28.K28Q045.datum244.exponent Elkies28.K28Q045.datum245.exponent
    Elkies28.K28Q045.datum243.root Elkies28.K28Q045.datum244.root Elkies28.K28Q045.datum245.root
    35660 35661 35662
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum243 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum243 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum243 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum244 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum244 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum244 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum245 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum245 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum245 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35662, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139597) =
      [(35660, 2), (35661, 2), (35662, 2)])

/-- Fully split scalar CSR row 139598, above 424547. -/
theorem row_139598 : ordinaryPi (FullData.A.row (139598 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 424547) := ⟨Elkies28.K28Q045.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139598 : Fin 149155) 424547
    Elkies28.K28Q045.datum249.translatedRoot Elkies28.K28Q045.datum250.translatedRoot Elkies28.K28Q045.datum251.translatedRoot
    Elkies28.K28Q045.datum249.exponent Elkies28.K28Q045.datum250.exponent Elkies28.K28Q045.datum251.exponent
    Elkies28.K28Q045.datum249.root Elkies28.K28Q045.datum250.root Elkies28.K28Q045.datum251.root
    35666 35667 35668
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum249 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum249 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum249 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum250 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum250 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum250 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum251 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum251 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum251 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35668, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139598) =
      [(35666, 2), (35667, 2), (35668, 2)])

/-- Fully split scalar CSR row 139599, above 424549. -/
theorem row_139599 : ordinaryPi (FullData.A.row (139599 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 424549) := ⟨Elkies28.K28Q045.datum252.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139599 : Fin 149155) 424549
    Elkies28.K28Q045.datum252.translatedRoot Elkies28.K28Q045.datum253.translatedRoot Elkies28.K28Q045.datum254.translatedRoot
    Elkies28.K28Q045.datum252.exponent Elkies28.K28Q045.datum253.exponent Elkies28.K28Q045.datum254.exponent
    Elkies28.K28Q045.datum252.root Elkies28.K28Q045.datum253.root Elkies28.K28Q045.datum254.root
    35669 35670 35671
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum252 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum252 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum252 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum253 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum253 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum253 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum254 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum254 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum254 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35671, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139599) =
      [(35669, 2), (35670, 2), (35671, 2)])

/-- Fully split scalar CSR row 139600, above 424577. -/
theorem row_139600 : ordinaryPi (FullData.A.row (139600 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 424577) := ⟨Elkies28.K28Q045.datum256.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139600 : Fin 149155) 424577
    Elkies28.K28Q045.datum256.translatedRoot Elkies28.K28Q045.datum257.translatedRoot Elkies28.K28Q045.datum258.translatedRoot
    Elkies28.K28Q045.datum256.exponent Elkies28.K28Q045.datum257.exponent Elkies28.K28Q045.datum258.exponent
    Elkies28.K28Q045.datum256.root Elkies28.K28Q045.datum257.root Elkies28.K28Q045.datum258.root
    35673 35674 35675
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum256 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum256 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum256 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum257 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum257 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum257 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35674, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum258 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum258 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum258 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35675, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139600) =
      [(35673, 2), (35674, 2), (35675, 2)])

/-- Fully split scalar CSR row 139601, above 424597. -/
theorem row_139601 : ordinaryPi (FullData.A.row (139601 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 424597) := ⟨Elkies28.K28Q045.datum259.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139601 : Fin 149155) 424597
    Elkies28.K28Q045.datum259.translatedRoot Elkies28.K28Q045.datum260.translatedRoot Elkies28.K28Q045.datum261.translatedRoot
    Elkies28.K28Q045.datum259.exponent Elkies28.K28Q045.datum260.exponent Elkies28.K28Q045.datum261.exponent
    Elkies28.K28Q045.datum259.root Elkies28.K28Q045.datum260.root Elkies28.K28Q045.datum261.root
    35676 35677 35678
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum259 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum259 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum259 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum260 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum260 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum260 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum261 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum261 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum261 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35678, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139601) =
      [(35676, 2), (35677, 2), (35678, 2)])

/-- Fully split scalar CSR row 139602, above 424811. -/
theorem row_139602 : ordinaryPi (FullData.A.row (139602 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 424811) := ⟨Elkies28.K28Q045.datum271.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139602 : Fin 149155) 424811
    Elkies28.K28Q045.datum271.translatedRoot Elkies28.K28Q045.datum272.translatedRoot Elkies28.K28Q045.datum273.translatedRoot
    Elkies28.K28Q045.datum271.exponent Elkies28.K28Q045.datum272.exponent Elkies28.K28Q045.datum273.exponent
    Elkies28.K28Q045.datum271.root Elkies28.K28Q045.datum272.root Elkies28.K28Q045.datum273.root
    35688 35689 35690
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum271 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum271 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum271 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum272 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum272 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum272 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum273 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum273 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum273 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35690, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139602) =
      [(35688, 2), (35689, 2), (35690, 2)])

/-- Fully split scalar CSR row 139603, above 424817. -/
theorem row_139603 : ordinaryPi (FullData.A.row (139603 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 424817) := ⟨Elkies28.K28Q045.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139603 : Fin 149155) 424817
    Elkies28.K28Q045.datum274.translatedRoot Elkies28.K28Q045.datum275.translatedRoot Elkies28.K28Q045.datum276.translatedRoot
    Elkies28.K28Q045.datum274.exponent Elkies28.K28Q045.datum275.exponent Elkies28.K28Q045.datum276.exponent
    Elkies28.K28Q045.datum274.root Elkies28.K28Q045.datum275.root Elkies28.K28Q045.datum276.root
    35691 35692 35693
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum274 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum274 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum274 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum275 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum275 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum275 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum276 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum276 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum276 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35693, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139603) =
      [(35691, 2), (35692, 2), (35693, 2)])

/-- Fully split scalar CSR row 139604, above 424843. -/
theorem row_139604 : ordinaryPi (FullData.A.row (139604 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 424843) := ⟨Elkies28.K28Q045.datum279.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139604 : Fin 149155) 424843
    Elkies28.K28Q045.datum279.translatedRoot Elkies28.K28Q045.datum280.translatedRoot Elkies28.K28Q045.datum281.translatedRoot
    Elkies28.K28Q045.datum279.exponent Elkies28.K28Q045.datum280.exponent Elkies28.K28Q045.datum281.exponent
    Elkies28.K28Q045.datum279.root Elkies28.K28Q045.datum280.root Elkies28.K28Q045.datum281.root
    35696 35697 35698
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum279 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum279 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum279 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum280 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum280 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum280 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum281 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum281 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum281 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35698, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139604) =
      [(35696, 2), (35697, 2), (35698, 2)])

/-- Fully split scalar CSR row 139605, above 424849. -/
theorem row_139605 : ordinaryPi (FullData.A.row (139605 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 424849) := ⟨Elkies28.K28Q045.datum282.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139605 : Fin 149155) 424849
    Elkies28.K28Q045.datum282.translatedRoot Elkies28.K28Q045.datum283.translatedRoot Elkies28.K28Q045.datum284.translatedRoot
    Elkies28.K28Q045.datum282.exponent Elkies28.K28Q045.datum283.exponent Elkies28.K28Q045.datum284.exponent
    Elkies28.K28Q045.datum282.root Elkies28.K28Q045.datum283.root Elkies28.K28Q045.datum284.root
    35699 35700 35701
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum282 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum282 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum282 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum283 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum283 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum283 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum284 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum284 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum284 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35701, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139605) =
      [(35699, 2), (35700, 2), (35701, 2)])

/-- Fully split scalar CSR row 139606, above 424867. -/
theorem row_139606 : ordinaryPi (FullData.A.row (139606 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 424867) := ⟨Elkies28.K28Q045.datum286.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139606 : Fin 149155) 424867
    Elkies28.K28Q045.datum286.translatedRoot Elkies28.K28Q045.datum287.translatedRoot Elkies28.K28Q045.datum288.translatedRoot
    Elkies28.K28Q045.datum286.exponent Elkies28.K28Q045.datum287.exponent Elkies28.K28Q045.datum288.exponent
    Elkies28.K28Q045.datum286.root Elkies28.K28Q045.datum287.root Elkies28.K28Q045.datum288.root
    35703 35704 35705
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum286 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum286 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum286 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35703, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum287 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum287 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum287 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum288 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum288 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum288 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35705, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139606) =
      [(35703, 2), (35704, 2), (35705, 2)])

/-- Fully split scalar CSR row 139607, above 424961. -/
theorem row_139607 : ordinaryPi (FullData.A.row (139607 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 424961) := ⟨Elkies28.K28Q045.datum291.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139607 : Fin 149155) 424961
    Elkies28.K28Q045.datum291.translatedRoot Elkies28.K28Q045.datum292.translatedRoot Elkies28.K28Q045.datum293.translatedRoot
    Elkies28.K28Q045.datum291.exponent Elkies28.K28Q045.datum292.exponent Elkies28.K28Q045.datum293.exponent
    Elkies28.K28Q045.datum291.root Elkies28.K28Q045.datum292.root Elkies28.K28Q045.datum293.root
    35708 35709 35710
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum291 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum291 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum291 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum292 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum292 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum292 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum293 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum293 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum293 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35710, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139607) =
      [(35708, 2), (35709, 2), (35710, 2)])

/-- Fully split scalar CSR row 139608, above 425147. -/
theorem row_139608 : ordinaryPi (FullData.A.row (139608 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 425147) := ⟨Elkies28.K28Q045.datum303.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139608 : Fin 149155) 425147
    Elkies28.K28Q045.datum303.translatedRoot Elkies28.K28Q045.datum304.translatedRoot Elkies28.K28Q045.datum305.translatedRoot
    Elkies28.K28Q045.datum303.exponent Elkies28.K28Q045.datum304.exponent Elkies28.K28Q045.datum305.exponent
    Elkies28.K28Q045.datum303.root Elkies28.K28Q045.datum304.root Elkies28.K28Q045.datum305.root
    35720 35721 35722
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum303 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum303 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum303 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum304 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum304 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum304 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum305 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum305 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum305 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35722, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139608) =
      [(35720, 2), (35721, 2), (35722, 2)])

/-- Fully split scalar CSR row 139609, above 425197. -/
theorem row_139609 : ordinaryPi (FullData.A.row (139609 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 425197) := ⟨Elkies28.K28Q045.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139609 : Fin 149155) 425197
    Elkies28.K28Q045.datum307.translatedRoot Elkies28.K28Q045.datum308.translatedRoot Elkies28.K28Q045.datum309.translatedRoot
    Elkies28.K28Q045.datum307.exponent Elkies28.K28Q045.datum308.exponent Elkies28.K28Q045.datum309.exponent
    Elkies28.K28Q045.datum307.root Elkies28.K28Q045.datum308.root Elkies28.K28Q045.datum309.root
    35724 35725 35726
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum307 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum307 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum307 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum308 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum308 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum308 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum309 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum309 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum309 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35726, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139609) =
      [(35724, 2), (35725, 2), (35726, 2)])

/-- Fully split scalar CSR row 139610, above 425273. -/
theorem row_139610 : ordinaryPi (FullData.A.row (139610 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 425273) := ⟨Elkies28.K28Q045.datum313.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139610 : Fin 149155) 425273
    Elkies28.K28Q045.datum313.translatedRoot Elkies28.K28Q045.datum314.translatedRoot Elkies28.K28Q045.datum315.translatedRoot
    Elkies28.K28Q045.datum313.exponent Elkies28.K28Q045.datum314.exponent Elkies28.K28Q045.datum315.exponent
    Elkies28.K28Q045.datum313.root Elkies28.K28Q045.datum314.root Elkies28.K28Q045.datum315.root
    35730 35731 35732
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum313 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum313 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum313 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum314 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum314 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum314 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum315 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum315 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum315 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35732, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139610) =
      [(35730, 2), (35731, 2), (35732, 2)])

/-- Fully split scalar CSR row 139611, above 425291. -/
theorem row_139611 : ordinaryPi (FullData.A.row (139611 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 425291) := ⟨Elkies28.K28Q045.datum318.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139611 : Fin 149155) 425291
    Elkies28.K28Q045.datum318.translatedRoot Elkies28.K28Q045.datum319.translatedRoot Elkies28.K28Q045.datum320.translatedRoot
    Elkies28.K28Q045.datum318.exponent Elkies28.K28Q045.datum319.exponent Elkies28.K28Q045.datum320.exponent
    Elkies28.K28Q045.datum318.root Elkies28.K28Q045.datum319.root Elkies28.K28Q045.datum320.root
    35735 35736 35737
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum318 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum318 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum318 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum319 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum319 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum319 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum320 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum320 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum320 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35737, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139611) =
      [(35735, 2), (35736, 2), (35737, 2)])

/-- Fully split scalar CSR row 139612, above 425317. -/
theorem row_139612 : ordinaryPi (FullData.A.row (139612 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 425317) := ⟨Elkies28.K28Q045.datum323.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139612 : Fin 149155) 425317
    Elkies28.K28Q045.datum323.translatedRoot Elkies28.K28Q045.datum324.translatedRoot Elkies28.K28Q045.datum325.translatedRoot
    Elkies28.K28Q045.datum323.exponent Elkies28.K28Q045.datum324.exponent Elkies28.K28Q045.datum325.exponent
    Elkies28.K28Q045.datum323.root Elkies28.K28Q045.datum324.root Elkies28.K28Q045.datum325.root
    35740 35741 35742
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum323 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum323 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum323 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum324 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum324 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum324 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum325 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum325 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum325 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35742, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139612) =
      [(35740, 2), (35741, 2), (35742, 2)])

/-- Fully split scalar CSR row 139613, above 425329. -/
theorem row_139613 : ordinaryPi (FullData.A.row (139613 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 425329) := ⟨Elkies28.K28Q045.datum326.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139613 : Fin 149155) 425329
    Elkies28.K28Q045.datum326.translatedRoot Elkies28.K28Q045.datum327.translatedRoot Elkies28.K28Q045.datum328.translatedRoot
    Elkies28.K28Q045.datum326.exponent Elkies28.K28Q045.datum327.exponent Elkies28.K28Q045.datum328.exponent
    Elkies28.K28Q045.datum326.root Elkies28.K28Q045.datum327.root Elkies28.K28Q045.datum328.root
    35743 35744 35745
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum326 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum326 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum326 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum327 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum327 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum327 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum328 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum328 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum328 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35745, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139613) =
      [(35743, 2), (35744, 2), (35745, 2)])

/-- Fully split scalar CSR row 139614, above 425393. -/
theorem row_139614 : ordinaryPi (FullData.A.row (139614 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 425393) := ⟨Elkies28.K28Q045.datum332.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139614 : Fin 149155) 425393
    Elkies28.K28Q045.datum332.translatedRoot Elkies28.K28Q045.datum333.translatedRoot Elkies28.K28Q045.datum334.translatedRoot
    Elkies28.K28Q045.datum332.exponent Elkies28.K28Q045.datum333.exponent Elkies28.K28Q045.datum334.exponent
    Elkies28.K28Q045.datum332.root Elkies28.K28Q045.datum333.root Elkies28.K28Q045.datum334.root
    35749 35750 35751
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum332 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum332 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum332 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35749, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum333 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum333 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum333 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35750, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum334 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum334 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum334 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35751, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139614) =
      [(35749, 2), (35750, 2), (35751, 2)])

/-- Fully split scalar CSR row 139615, above 425417. -/
theorem row_139615 : ordinaryPi (FullData.A.row (139615 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 425417) := ⟨Elkies28.K28Q045.datum335.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139615 : Fin 149155) 425417
    Elkies28.K28Q045.datum335.translatedRoot Elkies28.K28Q045.datum336.translatedRoot Elkies28.K28Q045.datum337.translatedRoot
    Elkies28.K28Q045.datum335.exponent Elkies28.K28Q045.datum336.exponent Elkies28.K28Q045.datum337.exponent
    Elkies28.K28Q045.datum335.root Elkies28.K28Q045.datum336.root Elkies28.K28Q045.datum337.root
    35752 35753 35754
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum335 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum335 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum335 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum336 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum336 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum336 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum337 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum337 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum337 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35754, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139615) =
      [(35752, 2), (35753, 2), (35754, 2)])

/-- Fully split scalar CSR row 139616, above 425473. -/
theorem row_139616 : ordinaryPi (FullData.A.row (139616 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 425473) := ⟨Elkies28.K28Q045.datum342.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139616 : Fin 149155) 425473
    Elkies28.K28Q045.datum342.translatedRoot Elkies28.K28Q045.datum343.translatedRoot Elkies28.K28Q045.datum344.translatedRoot
    Elkies28.K28Q045.datum342.exponent Elkies28.K28Q045.datum343.exponent Elkies28.K28Q045.datum344.exponent
    Elkies28.K28Q045.datum342.root Elkies28.K28Q045.datum343.root Elkies28.K28Q045.datum344.root
    35759 35760 35761
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum342 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum342 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum342 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35759, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum343 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum343 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum343 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum344 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum344 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum344 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35761, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139616) =
      [(35759, 2), (35760, 2), (35761, 2)])

/-- Fully split scalar CSR row 139617, above 425533. -/
theorem row_139617 : ordinaryPi (FullData.A.row (139617 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 425533) := ⟨Elkies28.K28Q045.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139617 : Fin 149155) 425533
    Elkies28.K28Q045.datum348.translatedRoot Elkies28.K28Q045.datum349.translatedRoot Elkies28.K28Q045.datum350.translatedRoot
    Elkies28.K28Q045.datum348.exponent Elkies28.K28Q045.datum349.exponent Elkies28.K28Q045.datum350.exponent
    Elkies28.K28Q045.datum348.root Elkies28.K28Q045.datum349.root Elkies28.K28Q045.datum350.root
    35765 35766 35767
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum348 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum348 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum348 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum349 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum349 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum349 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum350 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum350 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum350 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35767, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139617) =
      [(35765, 2), (35766, 2), (35767, 2)])

/-- Fully split scalar CSR row 139618, above 425713. -/
theorem row_139618 : ordinaryPi (FullData.A.row (139618 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 425713) := ⟨Elkies28.K28Q045.datum355.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139618 : Fin 149155) 425713
    Elkies28.K28Q045.datum355.translatedRoot Elkies28.K28Q045.datum356.translatedRoot Elkies28.K28Q045.datum357.translatedRoot
    Elkies28.K28Q045.datum355.exponent Elkies28.K28Q045.datum356.exponent Elkies28.K28Q045.datum357.exponent
    Elkies28.K28Q045.datum355.root Elkies28.K28Q045.datum356.root Elkies28.K28Q045.datum357.root
    35772 35773 35774
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum355 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum355 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum355 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum356 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum356 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum356 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum357 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum357 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum357 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35774, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139618) =
      [(35772, 2), (35773, 2), (35774, 2)])

/-- Fully split scalar CSR row 139619, above 425801. -/
theorem row_139619 : ordinaryPi (FullData.A.row (139619 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 425801) := ⟨Elkies28.K28Q045.datum361.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139619 : Fin 149155) 425801
    Elkies28.K28Q045.datum361.translatedRoot Elkies28.K28Q045.datum362.translatedRoot Elkies28.K28Q045.datum363.translatedRoot
    Elkies28.K28Q045.datum361.exponent Elkies28.K28Q045.datum362.exponent Elkies28.K28Q045.datum363.exponent
    Elkies28.K28Q045.datum361.root Elkies28.K28Q045.datum362.root Elkies28.K28Q045.datum363.root
    35778 35779 35780
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum361 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum361 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum361 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum362 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum362 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum362 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum363 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum363 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum363 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35780, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139619) =
      [(35778, 2), (35779, 2), (35780, 2)])

/-- Fully split scalar CSR row 139620, above 425879. -/
theorem row_139620 : ordinaryPi (FullData.A.row (139620 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 425879) := ⟨Elkies28.K28Q045.datum368.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139620 : Fin 149155) 425879
    Elkies28.K28Q045.datum368.translatedRoot Elkies28.K28Q045.datum369.translatedRoot Elkies28.K28Q045.datum370.translatedRoot
    Elkies28.K28Q045.datum368.exponent Elkies28.K28Q045.datum369.exponent Elkies28.K28Q045.datum370.exponent
    Elkies28.K28Q045.datum368.root Elkies28.K28Q045.datum369.root Elkies28.K28Q045.datum370.root
    35785 35786 35787
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum368 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum368 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum368 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum369 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum369 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum369 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum370 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum370 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum370 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35787, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139620) =
      [(35785, 2), (35786, 2), (35787, 2)])

/-- Fully split scalar CSR row 139621, above 425903. -/
theorem row_139621 : ordinaryPi (FullData.A.row (139621 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 425903) := ⟨Elkies28.K28Q045.datum372.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139621 : Fin 149155) 425903
    Elkies28.K28Q045.datum372.translatedRoot Elkies28.K28Q045.datum373.translatedRoot Elkies28.K28Q045.datum374.translatedRoot
    Elkies28.K28Q045.datum372.exponent Elkies28.K28Q045.datum373.exponent Elkies28.K28Q045.datum374.exponent
    Elkies28.K28Q045.datum372.root Elkies28.K28Q045.datum373.root Elkies28.K28Q045.datum374.root
    35789 35790 35791
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum372 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum372 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum372 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum373 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum373 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum373 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum374 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum374 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum374 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35791, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139621) =
      [(35789, 2), (35790, 2), (35791, 2)])

/-- Fully split scalar CSR row 139622, above 425977. -/
theorem row_139622 : ordinaryPi (FullData.A.row (139622 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 425977) := ⟨Elkies28.K28Q045.datum378.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139622 : Fin 149155) 425977
    Elkies28.K28Q045.datum378.translatedRoot Elkies28.K28Q045.datum379.translatedRoot Elkies28.K28Q045.datum380.translatedRoot
    Elkies28.K28Q045.datum378.exponent Elkies28.K28Q045.datum379.exponent Elkies28.K28Q045.datum380.exponent
    Elkies28.K28Q045.datum378.root Elkies28.K28Q045.datum379.root Elkies28.K28Q045.datum380.root
    35795 35796 35797
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum378 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum378 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum378 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35795, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum379 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum379 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum379 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum380 ∈ Elkies28.K28C178.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum380 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum380 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35797, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139622) =
      [(35795, 2), (35796, 2), (35797, 2)])

/-- Fully split scalar CSR row 139623, above 426077. -/
theorem row_139623 : ordinaryPi (FullData.A.row (139623 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 426077) := ⟨Elkies28.K28Q045.datum384.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139623 : Fin 149155) 426077
    Elkies28.K28Q045.datum384.translatedRoot Elkies28.K28Q045.datum385.translatedRoot Elkies28.K28Q045.datum386.translatedRoot
    Elkies28.K28Q045.datum384.exponent Elkies28.K28Q045.datum385.exponent Elkies28.K28Q045.datum386.exponent
    Elkies28.K28Q045.datum384.root Elkies28.K28Q045.datum385.root Elkies28.K28Q045.datum386.root
    35801 35802 35803
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum384 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum384 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum384 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum385 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum385 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum385 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum386 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum386 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum386 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35803, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139623) =
      [(35801, 2), (35802, 2), (35803, 2)])

/-- Fully split scalar CSR row 139624, above 426131. -/
theorem row_139624 : ordinaryPi (FullData.A.row (139624 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 426131) := ⟨Elkies28.K28Q045.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139624 : Fin 149155) 426131
    Elkies28.K28Q045.datum389.translatedRoot Elkies28.K28Q045.datum390.translatedRoot Elkies28.K28Q045.datum391.translatedRoot
    Elkies28.K28Q045.datum389.exponent Elkies28.K28Q045.datum390.exponent Elkies28.K28Q045.datum391.exponent
    Elkies28.K28Q045.datum389.root Elkies28.K28Q045.datum390.root Elkies28.K28Q045.datum391.root
    35806 35807 35808
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum389 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum389 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum389 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum390 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum390 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum390 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum391 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum391 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum391 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35808, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139624) =
      [(35806, 2), (35807, 2), (35808, 2)])

/-- Fully split scalar CSR row 139625, above 426193. -/
theorem row_139625 : ordinaryPi (FullData.A.row (139625 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 426193) := ⟨Elkies28.K28Q045.datum394.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139625 : Fin 149155) 426193
    Elkies28.K28Q045.datum394.translatedRoot Elkies28.K28Q045.datum395.translatedRoot Elkies28.K28Q045.datum396.translatedRoot
    Elkies28.K28Q045.datum394.exponent Elkies28.K28Q045.datum395.exponent Elkies28.K28Q045.datum396.exponent
    Elkies28.K28Q045.datum394.root Elkies28.K28Q045.datum395.root Elkies28.K28Q045.datum396.root
    35811 35812 35813
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum394 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum394 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum394 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum395 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum395 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum395 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35812, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum396 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum396 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum396 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35813, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139625) =
      [(35811, 2), (35812, 2), (35813, 2)])

/-- Fully split scalar CSR row 139626, above 426211. -/
theorem row_139626 : ordinaryPi (FullData.A.row (139626 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 426211) := ⟨Elkies28.K28Q045.datum398.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139626 : Fin 149155) 426211
    Elkies28.K28Q045.datum398.translatedRoot Elkies28.K28Q045.datum399.translatedRoot Elkies28.K28Q046.datum000.translatedRoot
    Elkies28.K28Q045.datum398.exponent Elkies28.K28Q045.datum399.exponent Elkies28.K28Q046.datum000.exponent
    Elkies28.K28Q045.datum398.root Elkies28.K28Q045.datum399.root Elkies28.K28Q046.datum000.root
    35815 35816 35817
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum398 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum398 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum398 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35815, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum399 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum399 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum399 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum000 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum000 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum000 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35817, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139626) =
      [(35815, 2), (35816, 2), (35817, 2)])

/-- Fully split scalar CSR row 139627, above 426469. -/
theorem row_139627 : ordinaryPi (FullData.A.row (139627 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 426469) := ⟨Elkies28.K28Q046.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139627 : Fin 149155) 426469
    Elkies28.K28Q046.datum014.translatedRoot Elkies28.K28Q046.datum015.translatedRoot Elkies28.K28Q046.datum016.translatedRoot
    Elkies28.K28Q046.datum014.exponent Elkies28.K28Q046.datum015.exponent Elkies28.K28Q046.datum016.exponent
    Elkies28.K28Q046.datum014.root Elkies28.K28Q046.datum015.root Elkies28.K28Q046.datum016.root
    35831 35832 35833
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum014 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum014 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum014 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35831, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum015 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum015 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum015 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum016 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum016 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum016 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35833, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139627) =
      [(35831, 2), (35832, 2), (35833, 2)])

/-- Fully split scalar CSR row 139628, above 426553. -/
theorem row_139628 : ordinaryPi (FullData.A.row (139628 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 426553) := ⟨Elkies28.K28Q046.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139628 : Fin 149155) 426553
    Elkies28.K28Q046.datum019.translatedRoot Elkies28.K28Q046.datum020.translatedRoot Elkies28.K28Q046.datum021.translatedRoot
    Elkies28.K28Q046.datum019.exponent Elkies28.K28Q046.datum020.exponent Elkies28.K28Q046.datum021.exponent
    Elkies28.K28Q046.datum019.root Elkies28.K28Q046.datum020.root Elkies28.K28Q046.datum021.root
    35836 35837 35838
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum019 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum019 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum019 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum020 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum020 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum020 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum021 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum021 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum021 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35838, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139628) =
      [(35836, 2), (35837, 2), (35838, 2)])

/-- Fully split scalar CSR row 139629, above 426583. -/
theorem row_139629 : ordinaryPi (FullData.A.row (139629 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 426583) := ⟨Elkies28.K28Q046.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139629 : Fin 149155) 426583
    Elkies28.K28Q046.datum023.translatedRoot Elkies28.K28Q046.datum024.translatedRoot Elkies28.K28Q046.datum025.translatedRoot
    Elkies28.K28Q046.datum023.exponent Elkies28.K28Q046.datum024.exponent Elkies28.K28Q046.datum025.exponent
    Elkies28.K28Q046.datum023.root Elkies28.K28Q046.datum024.root Elkies28.K28Q046.datum025.root
    35840 35841 35842
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum023 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum023 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum023 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum024 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum024 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum024 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum025 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum025 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum025 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35842, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139629) =
      [(35840, 2), (35841, 2), (35842, 2)])

/-- Fully split scalar CSR row 139630, above 426611. -/
theorem row_139630 : ordinaryPi (FullData.A.row (139630 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 426611) := ⟨Elkies28.K28Q046.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139630 : Fin 149155) 426611
    Elkies28.K28Q046.datum026.translatedRoot Elkies28.K28Q046.datum027.translatedRoot Elkies28.K28Q046.datum028.translatedRoot
    Elkies28.K28Q046.datum026.exponent Elkies28.K28Q046.datum027.exponent Elkies28.K28Q046.datum028.exponent
    Elkies28.K28Q046.datum026.root Elkies28.K28Q046.datum027.root Elkies28.K28Q046.datum028.root
    35843 35844 35845
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum026 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum026 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum026 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum027 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum027 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum027 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum028 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum028 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum028 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35845, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139630) =
      [(35843, 2), (35844, 2), (35845, 2)])

/-- Fully split scalar CSR row 139631, above 426737. -/
theorem row_139631 : ordinaryPi (FullData.A.row (139631 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 426737) := ⟨Elkies28.K28Q046.datum034.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139631 : Fin 149155) 426737
    Elkies28.K28Q046.datum034.translatedRoot Elkies28.K28Q046.datum035.translatedRoot Elkies28.K28Q046.datum036.translatedRoot
    Elkies28.K28Q046.datum034.exponent Elkies28.K28Q046.datum035.exponent Elkies28.K28Q046.datum036.exponent
    Elkies28.K28Q046.datum034.root Elkies28.K28Q046.datum035.root Elkies28.K28Q046.datum036.root
    35851 35852 35853
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum034 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum034 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum034 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum035 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum035 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum035 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum036 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum036 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum036 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35853, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139631) =
      [(35851, 2), (35852, 2), (35853, 2)])

/-- Fully split scalar CSR row 139632, above 426859. -/
theorem row_139632 : ordinaryPi (FullData.A.row (139632 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 426859) := ⟨Elkies28.K28Q046.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139632 : Fin 149155) 426859
    Elkies28.K28Q046.datum042.translatedRoot Elkies28.K28Q046.datum043.translatedRoot Elkies28.K28Q046.datum044.translatedRoot
    Elkies28.K28Q046.datum042.exponent Elkies28.K28Q046.datum043.exponent Elkies28.K28Q046.datum044.exponent
    Elkies28.K28Q046.datum042.root Elkies28.K28Q046.datum043.root Elkies28.K28Q046.datum044.root
    35859 35860 35861
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum042 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum042 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum042 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum043 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum043 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum043 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum044 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum044 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum044 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35861, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139632) =
      [(35859, 2), (35860, 2), (35861, 2)])

/-- Fully split scalar CSR row 139633, above 426893. -/
theorem row_139633 : ordinaryPi (FullData.A.row (139633 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 426893) := ⟨Elkies28.K28Q046.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139633 : Fin 149155) 426893
    Elkies28.K28Q046.datum047.translatedRoot Elkies28.K28Q046.datum048.translatedRoot Elkies28.K28Q046.datum049.translatedRoot
    Elkies28.K28Q046.datum047.exponent Elkies28.K28Q046.datum048.exponent Elkies28.K28Q046.datum049.exponent
    Elkies28.K28Q046.datum047.root Elkies28.K28Q046.datum048.root Elkies28.K28Q046.datum049.root
    35864 35865 35866
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum047 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum047 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum047 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35864, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum048 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum048 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum048 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35865, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum049 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum049 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum049 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35866, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139633) =
      [(35864, 2), (35865, 2), (35866, 2)])

/-- Fully split scalar CSR row 139634, above 426973. -/
theorem row_139634 : ordinaryPi (FullData.A.row (139634 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 426973) := ⟨Elkies28.K28Q046.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139634 : Fin 149155) 426973
    Elkies28.K28Q046.datum051.translatedRoot Elkies28.K28Q046.datum052.translatedRoot Elkies28.K28Q046.datum053.translatedRoot
    Elkies28.K28Q046.datum051.exponent Elkies28.K28Q046.datum052.exponent Elkies28.K28Q046.datum053.exponent
    Elkies28.K28Q046.datum051.root Elkies28.K28Q046.datum052.root Elkies28.K28Q046.datum053.root
    35868 35869 35870
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum051 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum051 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum051 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum052 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum052 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum052 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum053 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum053 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum053 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35870, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139634) =
      [(35868, 2), (35869, 2), (35870, 2)])

/-- Fully split scalar CSR row 139635, above 427013. -/
theorem row_139635 : ordinaryPi (FullData.A.row (139635 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 427013) := ⟨Elkies28.K28Q046.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139635 : Fin 149155) 427013
    Elkies28.K28Q046.datum056.translatedRoot Elkies28.K28Q046.datum057.translatedRoot Elkies28.K28Q046.datum058.translatedRoot
    Elkies28.K28Q046.datum056.exponent Elkies28.K28Q046.datum057.exponent Elkies28.K28Q046.datum058.exponent
    Elkies28.K28Q046.datum056.root Elkies28.K28Q046.datum057.root Elkies28.K28Q046.datum058.root
    35873 35874 35875
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum056 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum056 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum056 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum057 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum057 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum057 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum058 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum058 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum058 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35875, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139635) =
      [(35873, 2), (35874, 2), (35875, 2)])

/-- Fully split scalar CSR row 139636, above 427103. -/
theorem row_139636 : ordinaryPi (FullData.A.row (139636 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 427103) := ⟨Elkies28.K28Q046.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139636 : Fin 149155) 427103
    Elkies28.K28Q046.datum064.translatedRoot Elkies28.K28Q046.datum065.translatedRoot Elkies28.K28Q046.datum066.translatedRoot
    Elkies28.K28Q046.datum064.exponent Elkies28.K28Q046.datum065.exponent Elkies28.K28Q046.datum066.exponent
    Elkies28.K28Q046.datum064.root Elkies28.K28Q046.datum065.root Elkies28.K28Q046.datum066.root
    35881 35882 35883
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum064 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum064 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum064 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum065 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum065 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum065 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35882, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum066 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum066 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum066 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35883, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139636) =
      [(35881, 2), (35882, 2), (35883, 2)])

/-- Fully split scalar CSR row 139637, above 427117. -/
theorem row_139637 : ordinaryPi (FullData.A.row (139637 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 427117) := ⟨Elkies28.K28Q046.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139637 : Fin 149155) 427117
    Elkies28.K28Q046.datum067.translatedRoot Elkies28.K28Q046.datum068.translatedRoot Elkies28.K28Q046.datum069.translatedRoot
    Elkies28.K28Q046.datum067.exponent Elkies28.K28Q046.datum068.exponent Elkies28.K28Q046.datum069.exponent
    Elkies28.K28Q046.datum067.root Elkies28.K28Q046.datum068.root Elkies28.K28Q046.datum069.root
    35884 35885 35886
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum067 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum067 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum067 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum068 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum068 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum068 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum069 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum069 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum069 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35886, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139637) =
      [(35884, 2), (35885, 2), (35886, 2)])

/-- Fully split scalar CSR row 139638, above 427169. -/
theorem row_139638 : ordinaryPi (FullData.A.row (139638 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 427169) := ⟨Elkies28.K28Q046.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139638 : Fin 149155) 427169
    Elkies28.K28Q046.datum070.translatedRoot Elkies28.K28Q046.datum071.translatedRoot Elkies28.K28Q046.datum072.translatedRoot
    Elkies28.K28Q046.datum070.exponent Elkies28.K28Q046.datum071.exponent Elkies28.K28Q046.datum072.exponent
    Elkies28.K28Q046.datum070.root Elkies28.K28Q046.datum071.root Elkies28.K28Q046.datum072.root
    35887 35888 35889
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum070 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum070 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum070 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum071 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum071 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum071 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum072 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum072 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum072 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35889, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139638) =
      [(35887, 2), (35888, 2), (35889, 2)])

/-- Fully split scalar CSR row 139639, above 427237. -/
theorem row_139639 : ordinaryPi (FullData.A.row (139639 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 427237) := ⟨Elkies28.K28Q046.datum073.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139639 : Fin 149155) 427237
    Elkies28.K28Q046.datum073.translatedRoot Elkies28.K28Q046.datum074.translatedRoot Elkies28.K28Q046.datum075.translatedRoot
    Elkies28.K28Q046.datum073.exponent Elkies28.K28Q046.datum074.exponent Elkies28.K28Q046.datum075.exponent
    Elkies28.K28Q046.datum073.root Elkies28.K28Q046.datum074.root Elkies28.K28Q046.datum075.root
    35890 35891 35892
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum073 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum073 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum073 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum074 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum074 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum074 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum075 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum075 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum075 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35892, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139639) =
      [(35890, 2), (35891, 2), (35892, 2)])

/-- Fully split scalar CSR row 139640, above 427279. -/
theorem row_139640 : ordinaryPi (FullData.A.row (139640 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 427279) := ⟨Elkies28.K28Q046.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139640 : Fin 149155) 427279
    Elkies28.K28Q046.datum080.translatedRoot Elkies28.K28Q046.datum081.translatedRoot Elkies28.K28Q046.datum082.translatedRoot
    Elkies28.K28Q046.datum080.exponent Elkies28.K28Q046.datum081.exponent Elkies28.K28Q046.datum082.exponent
    Elkies28.K28Q046.datum080.root Elkies28.K28Q046.datum081.root Elkies28.K28Q046.datum082.root
    35897 35898 35899
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum080 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum080 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum080 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum081 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum081 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum081 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35898, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum082 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum082 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum082 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35899, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139640) =
      [(35897, 2), (35898, 2), (35899, 2)])

/-- Fully split scalar CSR row 139641, above 427283. -/
theorem row_139641 : ordinaryPi (FullData.A.row (139641 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 427283) := ⟨Elkies28.K28Q046.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139641 : Fin 149155) 427283
    Elkies28.K28Q046.datum083.translatedRoot Elkies28.K28Q046.datum084.translatedRoot Elkies28.K28Q046.datum085.translatedRoot
    Elkies28.K28Q046.datum083.exponent Elkies28.K28Q046.datum084.exponent Elkies28.K28Q046.datum085.exponent
    Elkies28.K28Q046.datum083.root Elkies28.K28Q046.datum084.root Elkies28.K28Q046.datum085.root
    35900 35901 35902
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum083 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum083 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum083 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum084 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum084 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum084 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum085 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum085 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum085 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35902, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139641) =
      [(35900, 2), (35901, 2), (35902, 2)])

/-- Fully split scalar CSR row 139642, above 427433. -/
theorem row_139642 : ordinaryPi (FullData.A.row (139642 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 427433) := ⟨Elkies28.K28Q046.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139642 : Fin 149155) 427433
    Elkies28.K28Q046.datum095.translatedRoot Elkies28.K28Q046.datum096.translatedRoot Elkies28.K28Q046.datum097.translatedRoot
    Elkies28.K28Q046.datum095.exponent Elkies28.K28Q046.datum096.exponent Elkies28.K28Q046.datum097.exponent
    Elkies28.K28Q046.datum095.root Elkies28.K28Q046.datum096.root Elkies28.K28Q046.datum097.root
    35912 35913 35914
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum095 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum095 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum095 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum096 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum096 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum096 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum097 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum097 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum097 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35914, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139642) =
      [(35912, 2), (35913, 2), (35914, 2)])

/-- Fully split scalar CSR row 139643, above 427477. -/
theorem row_139643 : ordinaryPi (FullData.A.row (139643 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 427477) := ⟨Elkies28.K28Q046.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139643 : Fin 149155) 427477
    Elkies28.K28Q046.datum100.translatedRoot Elkies28.K28Q046.datum101.translatedRoot Elkies28.K28Q046.datum102.translatedRoot
    Elkies28.K28Q046.datum100.exponent Elkies28.K28Q046.datum101.exponent Elkies28.K28Q046.datum102.exponent
    Elkies28.K28Q046.datum100.root Elkies28.K28Q046.datum101.root Elkies28.K28Q046.datum102.root
    35917 35918 35919
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum100 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum100 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum100 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum101 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum101 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum101 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum102 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum102 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum102 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35919, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139643) =
      [(35917, 2), (35918, 2), (35919, 2)])

/-- Fully split scalar CSR row 139644, above 427517. -/
theorem row_139644 : ordinaryPi (FullData.A.row (139644 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 427517) := ⟨Elkies28.K28Q046.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139644 : Fin 149155) 427517
    Elkies28.K28Q046.datum103.translatedRoot Elkies28.K28Q046.datum104.translatedRoot Elkies28.K28Q046.datum105.translatedRoot
    Elkies28.K28Q046.datum103.exponent Elkies28.K28Q046.datum104.exponent Elkies28.K28Q046.datum105.exponent
    Elkies28.K28Q046.datum103.root Elkies28.K28Q046.datum104.root Elkies28.K28Q046.datum105.root
    35920 35921 35922
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum103 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum103 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum103 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35920, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum104 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum104 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum104 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum105 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum105 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum105 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35922, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139644) =
      [(35920, 2), (35921, 2), (35922, 2)])

/-- Fully split scalar CSR row 139645, above 427523. -/
theorem row_139645 : ordinaryPi (FullData.A.row (139645 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 427523) := ⟨Elkies28.K28Q046.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139645 : Fin 149155) 427523
    Elkies28.K28Q046.datum106.translatedRoot Elkies28.K28Q046.datum107.translatedRoot Elkies28.K28Q046.datum108.translatedRoot
    Elkies28.K28Q046.datum106.exponent Elkies28.K28Q046.datum107.exponent Elkies28.K28Q046.datum108.exponent
    Elkies28.K28Q046.datum106.root Elkies28.K28Q046.datum107.root Elkies28.K28Q046.datum108.root
    35923 35924 35925
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum106 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum106 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum106 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum107 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum107 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum107 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum108 ∈ Elkies28.K28C179.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum108 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum108 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35925, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139645) =
      [(35923, 2), (35924, 2), (35925, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
