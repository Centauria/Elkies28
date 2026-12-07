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
/-- Fully split scalar CSR row 140746, above 514187. -/
theorem row_140746 : ordinaryPi (FullData.A.row (140746 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 514187) := ⟨Elkies28.K28Q062.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140746 : Fin 149155) 514187
    Elkies28.K28Q062.datum249.translatedRoot Elkies28.K28Q062.datum250.translatedRoot Elkies28.K28Q062.datum251.translatedRoot
    Elkies28.K28Q062.datum249.exponent Elkies28.K28Q062.datum250.exponent Elkies28.K28Q062.datum251.exponent
    Elkies28.K28Q062.datum249.root Elkies28.K28Q062.datum250.root Elkies28.K28Q062.datum251.root
    42466 42467 42468
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum249 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum249 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum249 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum250 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum250 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum250 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum251 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum251 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum251 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42468, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140746) =
      [(42466, 2), (42467, 2), (42468, 2)])

/-- Fully split scalar CSR row 140747, above 514229. -/
theorem row_140747 : ordinaryPi (FullData.A.row (140747 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 514229) := ⟨Elkies28.K28Q062.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140747 : Fin 149155) 514229
    Elkies28.K28Q062.datum254.translatedRoot Elkies28.K28Q062.datum255.translatedRoot Elkies28.K28Q062.datum256.translatedRoot
    Elkies28.K28Q062.datum254.exponent Elkies28.K28Q062.datum255.exponent Elkies28.K28Q062.datum256.exponent
    Elkies28.K28Q062.datum254.root Elkies28.K28Q062.datum255.root Elkies28.K28Q062.datum256.root
    42471 42472 42473
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum254 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum254 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum254 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum255 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum255 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum255 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum256 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum256 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum256 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42473, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140747) =
      [(42471, 2), (42472, 2), (42473, 2)])

/-- Fully split scalar CSR row 140748, above 514243. -/
theorem row_140748 : ordinaryPi (FullData.A.row (140748 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 514243) := ⟨Elkies28.K28Q062.datum257.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140748 : Fin 149155) 514243
    Elkies28.K28Q062.datum257.translatedRoot Elkies28.K28Q062.datum258.translatedRoot Elkies28.K28Q062.datum259.translatedRoot
    Elkies28.K28Q062.datum257.exponent Elkies28.K28Q062.datum258.exponent Elkies28.K28Q062.datum259.exponent
    Elkies28.K28Q062.datum257.root Elkies28.K28Q062.datum258.root Elkies28.K28Q062.datum259.root
    42474 42475 42476
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum257 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum257 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum257 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum258 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum258 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum258 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum259 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum259 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum259 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42476, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140748) =
      [(42474, 2), (42475, 2), (42476, 2)])

/-- Fully split scalar CSR row 140749, above 514249. -/
theorem row_140749 : ordinaryPi (FullData.A.row (140749 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 514249) := ⟨Elkies28.K28Q062.datum261.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140749 : Fin 149155) 514249
    Elkies28.K28Q062.datum261.translatedRoot Elkies28.K28Q062.datum262.translatedRoot Elkies28.K28Q062.datum263.translatedRoot
    Elkies28.K28Q062.datum261.exponent Elkies28.K28Q062.datum262.exponent Elkies28.K28Q062.datum263.exponent
    Elkies28.K28Q062.datum261.root Elkies28.K28Q062.datum262.root Elkies28.K28Q062.datum263.root
    42478 42479 42480
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum261 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum261 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum261 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum262 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum262 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum262 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum263 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum263 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum263 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42480, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140749) =
      [(42478, 2), (42479, 2), (42480, 2)])

/-- Fully split scalar CSR row 140750, above 514309. -/
theorem row_140750 : ordinaryPi (FullData.A.row (140750 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 514309) := ⟨Elkies28.K28Q062.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140750 : Fin 149155) 514309
    Elkies28.K28Q062.datum266.translatedRoot Elkies28.K28Q062.datum267.translatedRoot Elkies28.K28Q062.datum268.translatedRoot
    Elkies28.K28Q062.datum266.exponent Elkies28.K28Q062.datum267.exponent Elkies28.K28Q062.datum268.exponent
    Elkies28.K28Q062.datum266.root Elkies28.K28Q062.datum267.root Elkies28.K28Q062.datum268.root
    42483 42484 42485
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum266 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum266 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum266 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum267 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum267 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum267 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum268 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum268 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum268 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42485, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140750) =
      [(42483, 2), (42484, 2), (42485, 2)])

/-- Fully split scalar CSR row 140751, above 514357. -/
theorem row_140751 : ordinaryPi (FullData.A.row (140751 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 514357) := ⟨Elkies28.K28Q062.datum272.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140751 : Fin 149155) 514357
    Elkies28.K28Q062.datum272.translatedRoot Elkies28.K28Q062.datum273.translatedRoot Elkies28.K28Q062.datum274.translatedRoot
    Elkies28.K28Q062.datum272.exponent Elkies28.K28Q062.datum273.exponent Elkies28.K28Q062.datum274.exponent
    Elkies28.K28Q062.datum272.root Elkies28.K28Q062.datum273.root Elkies28.K28Q062.datum274.root
    42489 42490 42491
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum272 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum272 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum272 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum273 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum273 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum273 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42490, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum274 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum274 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum274 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42491, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140751) =
      [(42489, 2), (42490, 2), (42491, 2)])

/-- Fully split scalar CSR row 140752, above 514361. -/
theorem row_140752 : ordinaryPi (FullData.A.row (140752 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 514361) := ⟨Elkies28.K28Q062.datum275.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140752 : Fin 149155) 514361
    Elkies28.K28Q062.datum275.translatedRoot Elkies28.K28Q062.datum276.translatedRoot Elkies28.K28Q062.datum277.translatedRoot
    Elkies28.K28Q062.datum275.exponent Elkies28.K28Q062.datum276.exponent Elkies28.K28Q062.datum277.exponent
    Elkies28.K28Q062.datum275.root Elkies28.K28Q062.datum276.root Elkies28.K28Q062.datum277.root
    42492 42493 42494
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum275 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum275 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum275 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum276 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum276 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum276 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42493, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum277 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum277 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum277 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42494, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140752) =
      [(42492, 2), (42493, 2), (42494, 2)])

/-- Fully split scalar CSR row 140753, above 514379. -/
theorem row_140753 : ordinaryPi (FullData.A.row (140753 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 514379) := ⟨Elkies28.K28Q062.datum278.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140753 : Fin 149155) 514379
    Elkies28.K28Q062.datum278.translatedRoot Elkies28.K28Q062.datum279.translatedRoot Elkies28.K28Q062.datum280.translatedRoot
    Elkies28.K28Q062.datum278.exponent Elkies28.K28Q062.datum279.exponent Elkies28.K28Q062.datum280.exponent
    Elkies28.K28Q062.datum278.root Elkies28.K28Q062.datum279.root Elkies28.K28Q062.datum280.root
    42495 42496 42497
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum278 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum278 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum278 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum279 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum279 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum279 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum280 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum280 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum280 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42497, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140753) =
      [(42495, 2), (42496, 2), (42497, 2)])

/-- Fully split scalar CSR row 140754, above 514529. -/
theorem row_140754 : ordinaryPi (FullData.A.row (140754 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 514529) := ⟨Elkies28.K28Q062.datum287.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140754 : Fin 149155) 514529
    Elkies28.K28Q062.datum287.translatedRoot Elkies28.K28Q062.datum288.translatedRoot Elkies28.K28Q062.datum289.translatedRoot
    Elkies28.K28Q062.datum287.exponent Elkies28.K28Q062.datum288.exponent Elkies28.K28Q062.datum289.exponent
    Elkies28.K28Q062.datum287.root Elkies28.K28Q062.datum288.root Elkies28.K28Q062.datum289.root
    42504 42505 42506
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum287 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum287 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum287 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum288 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum288 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum288 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42505, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum289 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum289 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum289 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42506, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140754) =
      [(42504, 2), (42505, 2), (42506, 2)])

/-- Fully split scalar CSR row 140755, above 514571. -/
theorem row_140755 : ordinaryPi (FullData.A.row (140755 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 514571) := ⟨Elkies28.K28Q062.datum291.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140755 : Fin 149155) 514571
    Elkies28.K28Q062.datum291.translatedRoot Elkies28.K28Q062.datum292.translatedRoot Elkies28.K28Q062.datum293.translatedRoot
    Elkies28.K28Q062.datum291.exponent Elkies28.K28Q062.datum292.exponent Elkies28.K28Q062.datum293.exponent
    Elkies28.K28Q062.datum291.root Elkies28.K28Q062.datum292.root Elkies28.K28Q062.datum293.root
    42508 42509 42510
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum291 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum291 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum291 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum292 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum292 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum292 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42509, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum293 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum293 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum293 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42510, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140755) =
      [(42508, 2), (42509, 2), (42510, 2)])

/-- Fully split scalar CSR row 140756, above 514621. -/
theorem row_140756 : ordinaryPi (FullData.A.row (140756 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 514621) := ⟨Elkies28.K28Q062.datum294.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140756 : Fin 149155) 514621
    Elkies28.K28Q062.datum294.translatedRoot Elkies28.K28Q062.datum295.translatedRoot Elkies28.K28Q062.datum296.translatedRoot
    Elkies28.K28Q062.datum294.exponent Elkies28.K28Q062.datum295.exponent Elkies28.K28Q062.datum296.exponent
    Elkies28.K28Q062.datum294.root Elkies28.K28Q062.datum295.root Elkies28.K28Q062.datum296.root
    42511 42512 42513
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum294 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum294 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum294 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum295 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum295 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum295 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum296 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum296 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum296 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42513, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140756) =
      [(42511, 2), (42512, 2), (42513, 2)])

/-- Fully split scalar CSR row 140757, above 514637. -/
theorem row_140757 : ordinaryPi (FullData.A.row (140757 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 514637) := ⟨Elkies28.K28Q062.datum297.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140757 : Fin 149155) 514637
    Elkies28.K28Q062.datum297.translatedRoot Elkies28.K28Q062.datum298.translatedRoot Elkies28.K28Q062.datum299.translatedRoot
    Elkies28.K28Q062.datum297.exponent Elkies28.K28Q062.datum298.exponent Elkies28.K28Q062.datum299.exponent
    Elkies28.K28Q062.datum297.root Elkies28.K28Q062.datum298.root Elkies28.K28Q062.datum299.root
    42514 42515 42516
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum297 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum297 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum297 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum298 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum298 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum298 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum299 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum299 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum299 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42516, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140757) =
      [(42514, 2), (42515, 2), (42516, 2)])

/-- Fully split scalar CSR row 140758, above 514747. -/
theorem row_140758 : ordinaryPi (FullData.A.row (140758 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 514747) := ⟨Elkies28.K28Q062.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140758 : Fin 149155) 514747
    Elkies28.K28Q062.datum307.translatedRoot Elkies28.K28Q062.datum308.translatedRoot Elkies28.K28Q062.datum309.translatedRoot
    Elkies28.K28Q062.datum307.exponent Elkies28.K28Q062.datum308.exponent Elkies28.K28Q062.datum309.exponent
    Elkies28.K28Q062.datum307.root Elkies28.K28Q062.datum308.root Elkies28.K28Q062.datum309.root
    42524 42525 42526
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum307 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum307 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum307 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum308 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum308 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum308 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum309 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum309 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum309 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42526, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140758) =
      [(42524, 2), (42525, 2), (42526, 2)])

/-- Fully split scalar CSR row 140759, above 514933. -/
theorem row_140759 : ordinaryPi (FullData.A.row (140759 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 514933) := ⟨Elkies28.K28Q062.datum318.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140759 : Fin 149155) 514933
    Elkies28.K28Q062.datum318.translatedRoot Elkies28.K28Q062.datum319.translatedRoot Elkies28.K28Q062.datum320.translatedRoot
    Elkies28.K28Q062.datum318.exponent Elkies28.K28Q062.datum319.exponent Elkies28.K28Q062.datum320.exponent
    Elkies28.K28Q062.datum318.root Elkies28.K28Q062.datum319.root Elkies28.K28Q062.datum320.root
    42535 42536 42537
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum318 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum318 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum318 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum319 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum319 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum319 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum320 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum320 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum320 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42537, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140759) =
      [(42535, 2), (42536, 2), (42537, 2)])

/-- Fully split scalar CSR row 140760, above 514939. -/
theorem row_140760 : ordinaryPi (FullData.A.row (140760 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 514939) := ⟨Elkies28.K28Q062.datum321.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140760 : Fin 149155) 514939
    Elkies28.K28Q062.datum321.translatedRoot Elkies28.K28Q062.datum322.translatedRoot Elkies28.K28Q062.datum323.translatedRoot
    Elkies28.K28Q062.datum321.exponent Elkies28.K28Q062.datum322.exponent Elkies28.K28Q062.datum323.exponent
    Elkies28.K28Q062.datum321.root Elkies28.K28Q062.datum322.root Elkies28.K28Q062.datum323.root
    42538 42539 42540
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum321 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum321 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum321 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum322 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum322 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum322 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum323 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum323 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum323 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42540, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140760) =
      [(42538, 2), (42539, 2), (42540, 2)])

/-- Fully split scalar CSR row 140761, above 514967. -/
theorem row_140761 : ordinaryPi (FullData.A.row (140761 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 514967) := ⟨Elkies28.K28Q062.datum325.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140761 : Fin 149155) 514967
    Elkies28.K28Q062.datum325.translatedRoot Elkies28.K28Q062.datum326.translatedRoot Elkies28.K28Q062.datum327.translatedRoot
    Elkies28.K28Q062.datum325.exponent Elkies28.K28Q062.datum326.exponent Elkies28.K28Q062.datum327.exponent
    Elkies28.K28Q062.datum325.root Elkies28.K28Q062.datum326.root Elkies28.K28Q062.datum327.root
    42542 42543 42544
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum325 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum325 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum325 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum326 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum326 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum326 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum327 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum327 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum327 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42544, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140761) =
      [(42542, 2), (42543, 2), (42544, 2)])

/-- Fully split scalar CSR row 140762, above 515153. -/
theorem row_140762 : ordinaryPi (FullData.A.row (140762 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 515153) := ⟨Elkies28.K28Q062.datum331.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140762 : Fin 149155) 515153
    Elkies28.K28Q062.datum331.translatedRoot Elkies28.K28Q062.datum332.translatedRoot Elkies28.K28Q062.datum333.translatedRoot
    Elkies28.K28Q062.datum331.exponent Elkies28.K28Q062.datum332.exponent Elkies28.K28Q062.datum333.exponent
    Elkies28.K28Q062.datum331.root Elkies28.K28Q062.datum332.root Elkies28.K28Q062.datum333.root
    42548 42549 42550
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum331 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum331 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum331 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum332 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum332 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum332 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum333 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum333 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum333 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42550, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140762) =
      [(42548, 2), (42549, 2), (42550, 2)])

/-- Fully split scalar CSR row 140763, above 515233. -/
theorem row_140763 : ordinaryPi (FullData.A.row (140763 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 515233) := ⟨Elkies28.K28Q062.datum336.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140763 : Fin 149155) 515233
    Elkies28.K28Q062.datum336.translatedRoot Elkies28.K28Q062.datum337.translatedRoot Elkies28.K28Q062.datum338.translatedRoot
    Elkies28.K28Q062.datum336.exponent Elkies28.K28Q062.datum337.exponent Elkies28.K28Q062.datum338.exponent
    Elkies28.K28Q062.datum336.root Elkies28.K28Q062.datum337.root Elkies28.K28Q062.datum338.root
    42553 42554 42555
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum336 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum336 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum336 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum337 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum337 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum337 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum338 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum338 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum338 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42555, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140763) =
      [(42553, 2), (42554, 2), (42555, 2)])

/-- Fully split scalar CSR row 140764, above 515663. -/
theorem row_140764 : ordinaryPi (FullData.A.row (140764 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 515663) := ⟨Elkies28.K28Q062.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140764 : Fin 149155) 515663
    Elkies28.K28Q062.datum356.translatedRoot Elkies28.K28Q062.datum357.translatedRoot Elkies28.K28Q062.datum358.translatedRoot
    Elkies28.K28Q062.datum356.exponent Elkies28.K28Q062.datum357.exponent Elkies28.K28Q062.datum358.exponent
    Elkies28.K28Q062.datum356.root Elkies28.K28Q062.datum357.root Elkies28.K28Q062.datum358.root
    42573 42574 42575
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum356 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum356 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum356 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum357 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum357 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum357 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum358 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum358 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum358 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42575, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140764) =
      [(42573, 2), (42574, 2), (42575, 2)])

/-- Fully split scalar CSR row 140765, above 515773. -/
theorem row_140765 : ordinaryPi (FullData.A.row (140765 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 515773) := ⟨Elkies28.K28Q062.datum364.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140765 : Fin 149155) 515773
    Elkies28.K28Q062.datum364.translatedRoot Elkies28.K28Q062.datum365.translatedRoot Elkies28.K28Q062.datum366.translatedRoot
    Elkies28.K28Q062.datum364.exponent Elkies28.K28Q062.datum365.exponent Elkies28.K28Q062.datum366.exponent
    Elkies28.K28Q062.datum364.root Elkies28.K28Q062.datum365.root Elkies28.K28Q062.datum366.root
    42581 42582 42583
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum364 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum364 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum364 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum365 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum365 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum365 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum366 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum366 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum366 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42583, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140765) =
      [(42581, 2), (42582, 2), (42583, 2)])

/-- Fully split scalar CSR row 140766, above 515951. -/
theorem row_140766 : ordinaryPi (FullData.A.row (140766 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 515951) := ⟨Elkies28.K28Q062.datum377.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140766 : Fin 149155) 515951
    Elkies28.K28Q062.datum377.translatedRoot Elkies28.K28Q062.datum378.translatedRoot Elkies28.K28Q062.datum379.translatedRoot
    Elkies28.K28Q062.datum377.exponent Elkies28.K28Q062.datum378.exponent Elkies28.K28Q062.datum379.exponent
    Elkies28.K28Q062.datum377.root Elkies28.K28Q062.datum378.root Elkies28.K28Q062.datum379.root
    42594 42595 42596
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum377 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum377 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum377 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum378 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum378 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum378 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum379 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum379 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum379 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42596, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140766) =
      [(42594, 2), (42595, 2), (42596, 2)])

/-- Fully split scalar CSR row 140767, above 516017. -/
theorem row_140767 : ordinaryPi (FullData.A.row (140767 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 516017) := ⟨Elkies28.K28Q062.datum382.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140767 : Fin 149155) 516017
    Elkies28.K28Q062.datum382.translatedRoot Elkies28.K28Q062.datum383.translatedRoot Elkies28.K28Q062.datum384.translatedRoot
    Elkies28.K28Q062.datum382.exponent Elkies28.K28Q062.datum383.exponent Elkies28.K28Q062.datum384.exponent
    Elkies28.K28Q062.datum382.root Elkies28.K28Q062.datum383.root Elkies28.K28Q062.datum384.root
    42599 42600 42601
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum382 ∈ Elkies28.K28C212.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum382 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum382 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum383 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum383 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum383 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42600, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum384 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum384 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum384 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42601, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140767) =
      [(42599, 2), (42600, 2), (42601, 2)])

/-- Fully split scalar CSR row 140768, above 516163. -/
theorem row_140768 : ordinaryPi (FullData.A.row (140768 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 516163) := ⟨Elkies28.K28Q062.datum390.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140768 : Fin 149155) 516163
    Elkies28.K28Q062.datum390.translatedRoot Elkies28.K28Q062.datum391.translatedRoot Elkies28.K28Q062.datum392.translatedRoot
    Elkies28.K28Q062.datum390.exponent Elkies28.K28Q062.datum391.exponent Elkies28.K28Q062.datum392.exponent
    Elkies28.K28Q062.datum390.root Elkies28.K28Q062.datum391.root Elkies28.K28Q062.datum392.root
    42607 42608 42609
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum390 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum390 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum390 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42607, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum391 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum391 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum391 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum392 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum392 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum392 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42609, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140768) =
      [(42607, 2), (42608, 2), (42609, 2)])

/-- Fully split scalar CSR row 140769, above 516227. -/
theorem row_140769 : ordinaryPi (FullData.A.row (140769 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 516227) := ⟨Elkies28.K28Q062.datum398.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140769 : Fin 149155) 516227
    Elkies28.K28Q062.datum398.translatedRoot Elkies28.K28Q062.datum399.translatedRoot Elkies28.K28Q063.datum000.translatedRoot
    Elkies28.K28Q062.datum398.exponent Elkies28.K28Q062.datum399.exponent Elkies28.K28Q063.datum000.exponent
    Elkies28.K28Q062.datum398.root Elkies28.K28Q062.datum399.root Elkies28.K28Q063.datum000.root
    42615 42616 42617
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum398 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum398 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum398 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum399 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum399 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum399 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q062.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum000 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum000 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum000 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42617, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140769) =
      [(42615, 2), (42616, 2), (42617, 2)])

/-- Fully split scalar CSR row 140770, above 516293. -/
theorem row_140770 : ordinaryPi (FullData.A.row (140770 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 516293) := ⟨Elkies28.K28Q063.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140770 : Fin 149155) 516293
    Elkies28.K28Q063.datum005.translatedRoot Elkies28.K28Q063.datum006.translatedRoot Elkies28.K28Q063.datum007.translatedRoot
    Elkies28.K28Q063.datum005.exponent Elkies28.K28Q063.datum006.exponent Elkies28.K28Q063.datum007.exponent
    Elkies28.K28Q063.datum005.root Elkies28.K28Q063.datum006.root Elkies28.K28Q063.datum007.root
    42622 42623 42624
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum005 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum005 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum005 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum006 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum006 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum006 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum007 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum007 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum007 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42624, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140770) =
      [(42622, 2), (42623, 2), (42624, 2)])

/-- Fully split scalar CSR row 140771, above 516319. -/
theorem row_140771 : ordinaryPi (FullData.A.row (140771 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 516319) := ⟨Elkies28.K28Q063.datum008.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140771 : Fin 149155) 516319
    Elkies28.K28Q063.datum008.translatedRoot Elkies28.K28Q063.datum009.translatedRoot Elkies28.K28Q063.datum010.translatedRoot
    Elkies28.K28Q063.datum008.exponent Elkies28.K28Q063.datum009.exponent Elkies28.K28Q063.datum010.exponent
    Elkies28.K28Q063.datum008.root Elkies28.K28Q063.datum009.root Elkies28.K28Q063.datum010.root
    42625 42626 42627
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum008 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum008 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum008 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum009 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum009 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum009 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42626, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum010 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum010 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum010 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42627, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140771) =
      [(42625, 2), (42626, 2), (42627, 2)])

/-- Fully split scalar CSR row 140772, above 516361. -/
theorem row_140772 : ordinaryPi (FullData.A.row (140772 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 516361) := ⟨Elkies28.K28Q063.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140772 : Fin 149155) 516361
    Elkies28.K28Q063.datum013.translatedRoot Elkies28.K28Q063.datum014.translatedRoot Elkies28.K28Q063.datum015.translatedRoot
    Elkies28.K28Q063.datum013.exponent Elkies28.K28Q063.datum014.exponent Elkies28.K28Q063.datum015.exponent
    Elkies28.K28Q063.datum013.root Elkies28.K28Q063.datum014.root Elkies28.K28Q063.datum015.root
    42630 42631 42632
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum013 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum013 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum013 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum014 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum014 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum014 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum015 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum015 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum015 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42632, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140772) =
      [(42630, 2), (42631, 2), (42632, 2)])

/-- Fully split scalar CSR row 140773, above 516407. -/
theorem row_140773 : ordinaryPi (FullData.A.row (140773 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 516407) := ⟨Elkies28.K28Q063.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140773 : Fin 149155) 516407
    Elkies28.K28Q063.datum019.translatedRoot Elkies28.K28Q063.datum020.translatedRoot Elkies28.K28Q063.datum021.translatedRoot
    Elkies28.K28Q063.datum019.exponent Elkies28.K28Q063.datum020.exponent Elkies28.K28Q063.datum021.exponent
    Elkies28.K28Q063.datum019.root Elkies28.K28Q063.datum020.root Elkies28.K28Q063.datum021.root
    42636 42637 42638
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum019 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum019 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum019 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum020 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum020 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum020 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42637, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum021 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum021 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum021 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42638, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140773) =
      [(42636, 2), (42637, 2), (42638, 2)])

/-- Fully split scalar CSR row 140774, above 516431. -/
theorem row_140774 : ordinaryPi (FullData.A.row (140774 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 516431) := ⟨Elkies28.K28Q063.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140774 : Fin 149155) 516431
    Elkies28.K28Q063.datum022.translatedRoot Elkies28.K28Q063.datum023.translatedRoot Elkies28.K28Q063.datum024.translatedRoot
    Elkies28.K28Q063.datum022.exponent Elkies28.K28Q063.datum023.exponent Elkies28.K28Q063.datum024.exponent
    Elkies28.K28Q063.datum022.root Elkies28.K28Q063.datum023.root Elkies28.K28Q063.datum024.root
    42639 42640 42641
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum022 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum022 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum022 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum023 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum023 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum023 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum024 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum024 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum024 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42641, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140774) =
      [(42639, 2), (42640, 2), (42641, 2)])

/-- Fully split scalar CSR row 140775, above 516469. -/
theorem row_140775 : ordinaryPi (FullData.A.row (140775 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 516469) := ⟨Elkies28.K28Q063.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140775 : Fin 149155) 516469
    Elkies28.K28Q063.datum029.translatedRoot Elkies28.K28Q063.datum030.translatedRoot Elkies28.K28Q063.datum031.translatedRoot
    Elkies28.K28Q063.datum029.exponent Elkies28.K28Q063.datum030.exponent Elkies28.K28Q063.datum031.exponent
    Elkies28.K28Q063.datum029.root Elkies28.K28Q063.datum030.root Elkies28.K28Q063.datum031.root
    42646 42647 42648
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum029 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum029 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum029 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum030 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum030 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum030 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum031 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum031 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum031 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42648, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140775) =
      [(42646, 2), (42647, 2), (42648, 2)])

/-- Fully split scalar CSR row 140776, above 516493. -/
theorem row_140776 : ordinaryPi (FullData.A.row (140776 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 516493) := ⟨Elkies28.K28Q063.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140776 : Fin 149155) 516493
    Elkies28.K28Q063.datum032.translatedRoot Elkies28.K28Q063.datum033.translatedRoot Elkies28.K28Q063.datum034.translatedRoot
    Elkies28.K28Q063.datum032.exponent Elkies28.K28Q063.datum033.exponent Elkies28.K28Q063.datum034.exponent
    Elkies28.K28Q063.datum032.root Elkies28.K28Q063.datum033.root Elkies28.K28Q063.datum034.root
    42649 42650 42651
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum032 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum032 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum032 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum033 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum033 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum033 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum034 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum034 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum034 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42651, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140776) =
      [(42649, 2), (42650, 2), (42651, 2)])

/-- Fully split scalar CSR row 140777, above 516587. -/
theorem row_140777 : ordinaryPi (FullData.A.row (140777 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 516587) := ⟨Elkies28.K28Q063.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140777 : Fin 149155) 516587
    Elkies28.K28Q063.datum039.translatedRoot Elkies28.K28Q063.datum040.translatedRoot Elkies28.K28Q063.datum041.translatedRoot
    Elkies28.K28Q063.datum039.exponent Elkies28.K28Q063.datum040.exponent Elkies28.K28Q063.datum041.exponent
    Elkies28.K28Q063.datum039.root Elkies28.K28Q063.datum040.root Elkies28.K28Q063.datum041.root
    42656 42657 42658
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum039 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum039 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum039 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42656, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum040 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum040 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum040 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42657, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum041 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum041 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum041 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42658, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140777) =
      [(42656, 2), (42657, 2), (42658, 2)])

/-- Fully split scalar CSR row 140778, above 516623. -/
theorem row_140778 : ordinaryPi (FullData.A.row (140778 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 516623) := ⟨Elkies28.K28Q063.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140778 : Fin 149155) 516623
    Elkies28.K28Q063.datum047.translatedRoot Elkies28.K28Q063.datum048.translatedRoot Elkies28.K28Q063.datum049.translatedRoot
    Elkies28.K28Q063.datum047.exponent Elkies28.K28Q063.datum048.exponent Elkies28.K28Q063.datum049.exponent
    Elkies28.K28Q063.datum047.root Elkies28.K28Q063.datum048.root Elkies28.K28Q063.datum049.root
    42664 42665 42666
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum047 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum047 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum047 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum048 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum048 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum048 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum049 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum049 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum049 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42666, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140778) =
      [(42664, 2), (42665, 2), (42666, 2)])

/-- Fully split scalar CSR row 140779, above 516643. -/
theorem row_140779 : ordinaryPi (FullData.A.row (140779 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 516643) := ⟨Elkies28.K28Q063.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140779 : Fin 149155) 516643
    Elkies28.K28Q063.datum050.translatedRoot Elkies28.K28Q063.datum051.translatedRoot Elkies28.K28Q063.datum052.translatedRoot
    Elkies28.K28Q063.datum050.exponent Elkies28.K28Q063.datum051.exponent Elkies28.K28Q063.datum052.exponent
    Elkies28.K28Q063.datum050.root Elkies28.K28Q063.datum051.root Elkies28.K28Q063.datum052.root
    42667 42668 42669
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum050 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum050 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum050 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum051 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum051 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum051 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum052 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum052 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum052 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42669, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140779) =
      [(42667, 2), (42668, 2), (42669, 2)])

/-- Fully split scalar CSR row 140780, above 516689. -/
theorem row_140780 : ordinaryPi (FullData.A.row (140780 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 516689) := ⟨Elkies28.K28Q063.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140780 : Fin 149155) 516689
    Elkies28.K28Q063.datum053.translatedRoot Elkies28.K28Q063.datum054.translatedRoot Elkies28.K28Q063.datum055.translatedRoot
    Elkies28.K28Q063.datum053.exponent Elkies28.K28Q063.datum054.exponent Elkies28.K28Q063.datum055.exponent
    Elkies28.K28Q063.datum053.root Elkies28.K28Q063.datum054.root Elkies28.K28Q063.datum055.root
    42670 42671 42672
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum053 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum053 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum053 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum054 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum054 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum054 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum055 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum055 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum055 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42672, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140780) =
      [(42670, 2), (42671, 2), (42672, 2)])

/-- Fully split scalar CSR row 140781, above 516839. -/
theorem row_140781 : ordinaryPi (FullData.A.row (140781 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 516839) := ⟨Elkies28.K28Q063.datum060.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140781 : Fin 149155) 516839
    Elkies28.K28Q063.datum060.translatedRoot Elkies28.K28Q063.datum061.translatedRoot Elkies28.K28Q063.datum062.translatedRoot
    Elkies28.K28Q063.datum060.exponent Elkies28.K28Q063.datum061.exponent Elkies28.K28Q063.datum062.exponent
    Elkies28.K28Q063.datum060.root Elkies28.K28Q063.datum061.root Elkies28.K28Q063.datum062.root
    42677 42678 42679
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum060 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum060 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum060 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum061 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum061 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum061 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum062 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum062 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum062 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42679, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140781) =
      [(42677, 2), (42678, 2), (42679, 2)])

/-- Fully split scalar CSR row 140782, above 516877. -/
theorem row_140782 : ordinaryPi (FullData.A.row (140782 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 516877) := ⟨Elkies28.K28Q063.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140782 : Fin 149155) 516877
    Elkies28.K28Q063.datum063.translatedRoot Elkies28.K28Q063.datum064.translatedRoot Elkies28.K28Q063.datum065.translatedRoot
    Elkies28.K28Q063.datum063.exponent Elkies28.K28Q063.datum064.exponent Elkies28.K28Q063.datum065.exponent
    Elkies28.K28Q063.datum063.root Elkies28.K28Q063.datum064.root Elkies28.K28Q063.datum065.root
    42680 42681 42682
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum063 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum063 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum063 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum064 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum064 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum064 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum065 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum065 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum065 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42682, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140782) =
      [(42680, 2), (42681, 2), (42682, 2)])

/-- Fully split scalar CSR row 140783, above 516949. -/
theorem row_140783 : ordinaryPi (FullData.A.row (140783 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 516949) := ⟨Elkies28.K28Q063.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140783 : Fin 149155) 516949
    Elkies28.K28Q063.datum067.translatedRoot Elkies28.K28Q063.datum068.translatedRoot Elkies28.K28Q063.datum069.translatedRoot
    Elkies28.K28Q063.datum067.exponent Elkies28.K28Q063.datum068.exponent Elkies28.K28Q063.datum069.exponent
    Elkies28.K28Q063.datum067.root Elkies28.K28Q063.datum068.root Elkies28.K28Q063.datum069.root
    42684 42685 42686
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum067 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum067 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum067 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum068 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum068 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum068 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum069 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum069 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum069 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42686, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140783) =
      [(42684, 2), (42685, 2), (42686, 2)])

/-- Fully split scalar CSR row 140784, above 516959. -/
theorem row_140784 : ordinaryPi (FullData.A.row (140784 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 516959) := ⟨Elkies28.K28Q063.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140784 : Fin 149155) 516959
    Elkies28.K28Q063.datum070.translatedRoot Elkies28.K28Q063.datum071.translatedRoot Elkies28.K28Q063.datum072.translatedRoot
    Elkies28.K28Q063.datum070.exponent Elkies28.K28Q063.datum071.exponent Elkies28.K28Q063.datum072.exponent
    Elkies28.K28Q063.datum070.root Elkies28.K28Q063.datum071.root Elkies28.K28Q063.datum072.root
    42687 42688 42689
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum070 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum070 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum070 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum071 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum071 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum071 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum072 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum072 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum072 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42689, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140784) =
      [(42687, 2), (42688, 2), (42689, 2)])

/-- Fully split scalar CSR row 140785, above 516973. -/
theorem row_140785 : ordinaryPi (FullData.A.row (140785 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 516973) := ⟨Elkies28.K28Q063.datum073.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140785 : Fin 149155) 516973
    Elkies28.K28Q063.datum073.translatedRoot Elkies28.K28Q063.datum074.translatedRoot Elkies28.K28Q063.datum075.translatedRoot
    Elkies28.K28Q063.datum073.exponent Elkies28.K28Q063.datum074.exponent Elkies28.K28Q063.datum075.exponent
    Elkies28.K28Q063.datum073.root Elkies28.K28Q063.datum074.root Elkies28.K28Q063.datum075.root
    42690 42691 42692
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum073 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum073 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum073 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum074 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum074 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum074 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum075 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum075 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum075 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42692, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140785) =
      [(42690, 2), (42691, 2), (42692, 2)])

/-- Fully split scalar CSR row 140786, above 517067. -/
theorem row_140786 : ordinaryPi (FullData.A.row (140786 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 517067) := ⟨Elkies28.K28Q063.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140786 : Fin 149155) 517067
    Elkies28.K28Q063.datum080.translatedRoot Elkies28.K28Q063.datum081.translatedRoot Elkies28.K28Q063.datum082.translatedRoot
    Elkies28.K28Q063.datum080.exponent Elkies28.K28Q063.datum081.exponent Elkies28.K28Q063.datum082.exponent
    Elkies28.K28Q063.datum080.root Elkies28.K28Q063.datum081.root Elkies28.K28Q063.datum082.root
    42697 42698 42699
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum080 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum080 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum080 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum081 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum081 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum081 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42698, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum082 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum082 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum082 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42699, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140786) =
      [(42697, 2), (42698, 2), (42699, 2)])

/-- Fully split scalar CSR row 140787, above 517079. -/
theorem row_140787 : ordinaryPi (FullData.A.row (140787 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 517079) := ⟨Elkies28.K28Q063.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140787 : Fin 149155) 517079
    Elkies28.K28Q063.datum083.translatedRoot Elkies28.K28Q063.datum084.translatedRoot Elkies28.K28Q063.datum085.translatedRoot
    Elkies28.K28Q063.datum083.exponent Elkies28.K28Q063.datum084.exponent Elkies28.K28Q063.datum085.exponent
    Elkies28.K28Q063.datum083.root Elkies28.K28Q063.datum084.root Elkies28.K28Q063.datum085.root
    42700 42701 42702
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum083 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum083 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum083 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum084 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum084 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum084 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum085 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum085 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum085 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42702, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140787) =
      [(42700, 2), (42701, 2), (42702, 2)])

/-- Fully split scalar CSR row 140788, above 517091. -/
theorem row_140788 : ordinaryPi (FullData.A.row (140788 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 517091) := ⟨Elkies28.K28Q063.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140788 : Fin 149155) 517091
    Elkies28.K28Q063.datum087.translatedRoot Elkies28.K28Q063.datum088.translatedRoot Elkies28.K28Q063.datum089.translatedRoot
    Elkies28.K28Q063.datum087.exponent Elkies28.K28Q063.datum088.exponent Elkies28.K28Q063.datum089.exponent
    Elkies28.K28Q063.datum087.root Elkies28.K28Q063.datum088.root Elkies28.K28Q063.datum089.root
    42704 42705 42706
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum087 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum087 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum087 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum088 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum088 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum088 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum089 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum089 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum089 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42706, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140788) =
      [(42704, 2), (42705, 2), (42706, 2)])

/-- Fully split scalar CSR row 140789, above 517241. -/
theorem row_140789 : ordinaryPi (FullData.A.row (140789 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 517241) := ⟨Elkies28.K28Q063.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140789 : Fin 149155) 517241
    Elkies28.K28Q063.datum096.translatedRoot Elkies28.K28Q063.datum097.translatedRoot Elkies28.K28Q063.datum098.translatedRoot
    Elkies28.K28Q063.datum096.exponent Elkies28.K28Q063.datum097.exponent Elkies28.K28Q063.datum098.exponent
    Elkies28.K28Q063.datum096.root Elkies28.K28Q063.datum097.root Elkies28.K28Q063.datum098.root
    42713 42714 42715
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum096 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum096 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum096 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42713, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum097 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum097 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum097 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42714, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum098 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum098 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum098 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42715, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140789) =
      [(42713, 2), (42714, 2), (42715, 2)])

/-- Fully split scalar CSR row 140790, above 517243. -/
theorem row_140790 : ordinaryPi (FullData.A.row (140790 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 517243) := ⟨Elkies28.K28Q063.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140790 : Fin 149155) 517243
    Elkies28.K28Q063.datum099.translatedRoot Elkies28.K28Q063.datum100.translatedRoot Elkies28.K28Q063.datum101.translatedRoot
    Elkies28.K28Q063.datum099.exponent Elkies28.K28Q063.datum100.exponent Elkies28.K28Q063.datum101.exponent
    Elkies28.K28Q063.datum099.root Elkies28.K28Q063.datum100.root Elkies28.K28Q063.datum101.root
    42716 42717 42718
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum099 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum099 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum099 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum100 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum100 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum100 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum101 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum101 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum101 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42718, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140790) =
      [(42716, 2), (42717, 2), (42718, 2)])

/-- Fully split scalar CSR row 140791, above 517249. -/
theorem row_140791 : ordinaryPi (FullData.A.row (140791 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 517249) := ⟨Elkies28.K28Q063.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140791 : Fin 149155) 517249
    Elkies28.K28Q063.datum102.translatedRoot Elkies28.K28Q063.datum103.translatedRoot Elkies28.K28Q063.datum104.translatedRoot
    Elkies28.K28Q063.datum102.exponent Elkies28.K28Q063.datum103.exponent Elkies28.K28Q063.datum104.exponent
    Elkies28.K28Q063.datum102.root Elkies28.K28Q063.datum103.root Elkies28.K28Q063.datum104.root
    42719 42720 42721
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum102 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum102 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum102 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum103 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum103 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum103 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum104 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum104 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum104 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42721, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140791) =
      [(42719, 2), (42720, 2), (42721, 2)])

/-- Fully split scalar CSR row 140792, above 517289. -/
theorem row_140792 : ordinaryPi (FullData.A.row (140792 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 517289) := ⟨Elkies28.K28Q063.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140792 : Fin 149155) 517289
    Elkies28.K28Q063.datum105.translatedRoot Elkies28.K28Q063.datum106.translatedRoot Elkies28.K28Q063.datum107.translatedRoot
    Elkies28.K28Q063.datum105.exponent Elkies28.K28Q063.datum106.exponent Elkies28.K28Q063.datum107.exponent
    Elkies28.K28Q063.datum105.root Elkies28.K28Q063.datum106.root Elkies28.K28Q063.datum107.root
    42722 42723 42724
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum105 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum105 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum105 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum106 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum106 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum106 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum107 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum107 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum107 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42724, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140792) =
      [(42722, 2), (42723, 2), (42724, 2)])

/-- Fully split scalar CSR row 140793, above 517303. -/
theorem row_140793 : ordinaryPi (FullData.A.row (140793 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 517303) := ⟨Elkies28.K28Q063.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140793 : Fin 149155) 517303
    Elkies28.K28Q063.datum108.translatedRoot Elkies28.K28Q063.datum109.translatedRoot Elkies28.K28Q063.datum110.translatedRoot
    Elkies28.K28Q063.datum108.exponent Elkies28.K28Q063.datum109.exponent Elkies28.K28Q063.datum110.exponent
    Elkies28.K28Q063.datum108.root Elkies28.K28Q063.datum109.root Elkies28.K28Q063.datum110.root
    42725 42726 42727
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum108 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum108 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum108 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum109 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum109 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum109 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum110 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum110 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum110 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42727, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140793) =
      [(42725, 2), (42726, 2), (42727, 2)])

/-- Fully split scalar CSR row 140794, above 517457. -/
theorem row_140794 : ordinaryPi (FullData.A.row (140794 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 517457) := ⟨Elkies28.K28Q063.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140794 : Fin 149155) 517457
    Elkies28.K28Q063.datum119.translatedRoot Elkies28.K28Q063.datum120.translatedRoot Elkies28.K28Q063.datum121.translatedRoot
    Elkies28.K28Q063.datum119.exponent Elkies28.K28Q063.datum120.exponent Elkies28.K28Q063.datum121.exponent
    Elkies28.K28Q063.datum119.root Elkies28.K28Q063.datum120.root Elkies28.K28Q063.datum121.root
    42736 42737 42738
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum119 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum119 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum119 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum120 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum120 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum120 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum121 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum121 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum121 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42738, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140794) =
      [(42736, 2), (42737, 2), (42738, 2)])

/-- Fully split scalar CSR row 140795, above 517471. -/
theorem row_140795 : ordinaryPi (FullData.A.row (140795 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 517471) := ⟨Elkies28.K28Q063.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140795 : Fin 149155) 517471
    Elkies28.K28Q063.datum124.translatedRoot Elkies28.K28Q063.datum125.translatedRoot Elkies28.K28Q063.datum126.translatedRoot
    Elkies28.K28Q063.datum124.exponent Elkies28.K28Q063.datum125.exponent Elkies28.K28Q063.datum126.exponent
    Elkies28.K28Q063.datum124.root Elkies28.K28Q063.datum125.root Elkies28.K28Q063.datum126.root
    42741 42742 42743
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum124 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum124 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum124 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum125 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum125 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum125 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum126 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum126 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum126 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42743, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140795) =
      [(42741, 2), (42742, 2), (42743, 2)])

/-- Fully split scalar CSR row 140796, above 517481. -/
theorem row_140796 : ordinaryPi (FullData.A.row (140796 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 517481) := ⟨Elkies28.K28Q063.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140796 : Fin 149155) 517481
    Elkies28.K28Q063.datum127.translatedRoot Elkies28.K28Q063.datum128.translatedRoot Elkies28.K28Q063.datum129.translatedRoot
    Elkies28.K28Q063.datum127.exponent Elkies28.K28Q063.datum128.exponent Elkies28.K28Q063.datum129.exponent
    Elkies28.K28Q063.datum127.root Elkies28.K28Q063.datum128.root Elkies28.K28Q063.datum129.root
    42744 42745 42746
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum127 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum127 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum127 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum128 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum128 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum128 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum129 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum129 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum129 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42746, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140796) =
      [(42744, 2), (42745, 2), (42746, 2)])

/-- Fully split scalar CSR row 140797, above 517507. -/
theorem row_140797 : ordinaryPi (FullData.A.row (140797 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 517507) := ⟨Elkies28.K28Q063.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140797 : Fin 149155) 517507
    Elkies28.K28Q063.datum130.translatedRoot Elkies28.K28Q063.datum131.translatedRoot Elkies28.K28Q063.datum132.translatedRoot
    Elkies28.K28Q063.datum130.exponent Elkies28.K28Q063.datum131.exponent Elkies28.K28Q063.datum132.exponent
    Elkies28.K28Q063.datum130.root Elkies28.K28Q063.datum131.root Elkies28.K28Q063.datum132.root
    42747 42748 42749
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum130 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum130 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum130 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum131 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum131 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum131 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum132 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum132 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum132 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42749, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140797) =
      [(42747, 2), (42748, 2), (42749, 2)])

/-- Fully split scalar CSR row 140798, above 517547. -/
theorem row_140798 : ordinaryPi (FullData.A.row (140798 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 517547) := ⟨Elkies28.K28Q063.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140798 : Fin 149155) 517547
    Elkies28.K28Q063.datum135.translatedRoot Elkies28.K28Q063.datum136.translatedRoot Elkies28.K28Q063.datum137.translatedRoot
    Elkies28.K28Q063.datum135.exponent Elkies28.K28Q063.datum136.exponent Elkies28.K28Q063.datum137.exponent
    Elkies28.K28Q063.datum135.root Elkies28.K28Q063.datum136.root Elkies28.K28Q063.datum137.root
    42752 42753 42754
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum135 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum135 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum135 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum136 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum136 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum136 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum137 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum137 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum137 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42754, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140798) =
      [(42752, 2), (42753, 2), (42754, 2)])

/-- Fully split scalar CSR row 140799, above 517613. -/
theorem row_140799 : ordinaryPi (FullData.A.row (140799 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 517613) := ⟨Elkies28.K28Q063.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140799 : Fin 149155) 517613
    Elkies28.K28Q063.datum143.translatedRoot Elkies28.K28Q063.datum144.translatedRoot Elkies28.K28Q063.datum145.translatedRoot
    Elkies28.K28Q063.datum143.exponent Elkies28.K28Q063.datum144.exponent Elkies28.K28Q063.datum145.exponent
    Elkies28.K28Q063.datum143.root Elkies28.K28Q063.datum144.root Elkies28.K28Q063.datum145.root
    42760 42761 42762
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum143 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum143 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum143 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum144 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum144 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum144 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum145 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum145 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum145 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42762, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140799) =
      [(42760, 2), (42761, 2), (42762, 2)])

/-- Fully split scalar CSR row 140800, above 517619. -/
theorem row_140800 : ordinaryPi (FullData.A.row (140800 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 517619) := ⟨Elkies28.K28Q063.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140800 : Fin 149155) 517619
    Elkies28.K28Q063.datum146.translatedRoot Elkies28.K28Q063.datum147.translatedRoot Elkies28.K28Q063.datum148.translatedRoot
    Elkies28.K28Q063.datum146.exponent Elkies28.K28Q063.datum147.exponent Elkies28.K28Q063.datum148.exponent
    Elkies28.K28Q063.datum146.root Elkies28.K28Q063.datum147.root Elkies28.K28Q063.datum148.root
    42763 42764 42765
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum146 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum146 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum146 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum147 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum147 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum147 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum148 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum148 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum148 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42765, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140800) =
      [(42763, 2), (42764, 2), (42765, 2)])

/-- Fully split scalar CSR row 140801, above 517729. -/
theorem row_140801 : ordinaryPi (FullData.A.row (140801 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 517729) := ⟨Elkies28.K28Q063.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140801 : Fin 149155) 517729
    Elkies28.K28Q063.datum153.translatedRoot Elkies28.K28Q063.datum154.translatedRoot Elkies28.K28Q063.datum155.translatedRoot
    Elkies28.K28Q063.datum153.exponent Elkies28.K28Q063.datum154.exponent Elkies28.K28Q063.datum155.exponent
    Elkies28.K28Q063.datum153.root Elkies28.K28Q063.datum154.root Elkies28.K28Q063.datum155.root
    42770 42771 42772
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum153 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum153 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum153 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum154 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum154 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum154 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42771, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum155 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum155 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum155 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42772, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140801) =
      [(42770, 2), (42771, 2), (42772, 2)])

/-- Fully split scalar CSR row 140802, above 517949. -/
theorem row_140802 : ordinaryPi (FullData.A.row (140802 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 517949) := ⟨Elkies28.K28Q063.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140802 : Fin 149155) 517949
    Elkies28.K28Q063.datum163.translatedRoot Elkies28.K28Q063.datum164.translatedRoot Elkies28.K28Q063.datum165.translatedRoot
    Elkies28.K28Q063.datum163.exponent Elkies28.K28Q063.datum164.exponent Elkies28.K28Q063.datum165.exponent
    Elkies28.K28Q063.datum163.root Elkies28.K28Q063.datum164.root Elkies28.K28Q063.datum165.root
    42780 42781 42782
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum163 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum163 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum163 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum164 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum164 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum164 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum165 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum165 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum165 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42782, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140802) =
      [(42780, 2), (42781, 2), (42782, 2)])

/-- Fully split scalar CSR row 140803, above 517999. -/
theorem row_140803 : ordinaryPi (FullData.A.row (140803 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 517999) := ⟨Elkies28.K28Q063.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140803 : Fin 149155) 517999
    Elkies28.K28Q063.datum168.translatedRoot Elkies28.K28Q063.datum169.translatedRoot Elkies28.K28Q063.datum170.translatedRoot
    Elkies28.K28Q063.datum168.exponent Elkies28.K28Q063.datum169.exponent Elkies28.K28Q063.datum170.exponent
    Elkies28.K28Q063.datum168.root Elkies28.K28Q063.datum169.root Elkies28.K28Q063.datum170.root
    42785 42786 42787
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum168 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum168 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum168 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum169 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum169 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum169 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum170 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum170 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum170 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42787, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140803) =
      [(42785, 2), (42786, 2), (42787, 2)])

/-- Fully split scalar CSR row 140804, above 518047. -/
theorem row_140804 : ordinaryPi (FullData.A.row (140804 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 518047) := ⟨Elkies28.K28Q063.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140804 : Fin 149155) 518047
    Elkies28.K28Q063.datum171.translatedRoot Elkies28.K28Q063.datum172.translatedRoot Elkies28.K28Q063.datum173.translatedRoot
    Elkies28.K28Q063.datum171.exponent Elkies28.K28Q063.datum172.exponent Elkies28.K28Q063.datum173.exponent
    Elkies28.K28Q063.datum171.root Elkies28.K28Q063.datum172.root Elkies28.K28Q063.datum173.root
    42788 42789 42790
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum171 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum171 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum171 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum172 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum172 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum172 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum173 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum173 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum173 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42790, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140804) =
      [(42788, 2), (42789, 2), (42790, 2)])

/-- Fully split scalar CSR row 140805, above 518057. -/
theorem row_140805 : ordinaryPi (FullData.A.row (140805 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 518057) := ⟨Elkies28.K28Q063.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140805 : Fin 149155) 518057
    Elkies28.K28Q063.datum174.translatedRoot Elkies28.K28Q063.datum175.translatedRoot Elkies28.K28Q063.datum176.translatedRoot
    Elkies28.K28Q063.datum174.exponent Elkies28.K28Q063.datum175.exponent Elkies28.K28Q063.datum176.exponent
    Elkies28.K28Q063.datum174.root Elkies28.K28Q063.datum175.root Elkies28.K28Q063.datum176.root
    42791 42792 42793
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum174 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum174 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum174 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum175 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum175 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum175 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum176 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum176 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum176 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42793, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140805) =
      [(42791, 2), (42792, 2), (42793, 2)])

/-- Fully split scalar CSR row 140806, above 518113. -/
theorem row_140806 : ordinaryPi (FullData.A.row (140806 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 518113) := ⟨Elkies28.K28Q063.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140806 : Fin 149155) 518113
    Elkies28.K28Q063.datum180.translatedRoot Elkies28.K28Q063.datum181.translatedRoot Elkies28.K28Q063.datum182.translatedRoot
    Elkies28.K28Q063.datum180.exponent Elkies28.K28Q063.datum181.exponent Elkies28.K28Q063.datum182.exponent
    Elkies28.K28Q063.datum180.root Elkies28.K28Q063.datum181.root Elkies28.K28Q063.datum182.root
    42797 42798 42799
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum180 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum180 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum180 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum181 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum181 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum181 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum182 ∈ Elkies28.K28C213.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum182 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum182 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42799, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140806) =
      [(42797, 2), (42798, 2), (42799, 2)])

/-- Fully split scalar CSR row 140807, above 518129. -/
theorem row_140807 : ordinaryPi (FullData.A.row (140807 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 518129) := ⟨Elkies28.K28Q063.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140807 : Fin 149155) 518129
    Elkies28.K28Q063.datum184.translatedRoot Elkies28.K28Q063.datum185.translatedRoot Elkies28.K28Q063.datum186.translatedRoot
    Elkies28.K28Q063.datum184.exponent Elkies28.K28Q063.datum185.exponent Elkies28.K28Q063.datum186.exponent
    Elkies28.K28Q063.datum184.root Elkies28.K28Q063.datum185.root Elkies28.K28Q063.datum186.root
    42801 42802 42803
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum184 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum184 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum184 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum185 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum185 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum185 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum186 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum186 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum186 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42803, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140807) =
      [(42801, 2), (42802, 2), (42803, 2)])

/-- Fully split scalar CSR row 140808, above 518131. -/
theorem row_140808 : ordinaryPi (FullData.A.row (140808 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 518131) := ⟨Elkies28.K28Q063.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140808 : Fin 149155) 518131
    Elkies28.K28Q063.datum187.translatedRoot Elkies28.K28Q063.datum188.translatedRoot Elkies28.K28Q063.datum189.translatedRoot
    Elkies28.K28Q063.datum187.exponent Elkies28.K28Q063.datum188.exponent Elkies28.K28Q063.datum189.exponent
    Elkies28.K28Q063.datum187.root Elkies28.K28Q063.datum188.root Elkies28.K28Q063.datum189.root
    42804 42805 42806
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum187 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum187 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum187 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum188 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum188 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum188 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum189 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum189 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum189 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42806, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140808) =
      [(42804, 2), (42805, 2), (42806, 2)])

/-- Fully split scalar CSR row 140809, above 518153. -/
theorem row_140809 : ordinaryPi (FullData.A.row (140809 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 518153) := ⟨Elkies28.K28Q063.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140809 : Fin 149155) 518153
    Elkies28.K28Q063.datum190.translatedRoot Elkies28.K28Q063.datum191.translatedRoot Elkies28.K28Q063.datum192.translatedRoot
    Elkies28.K28Q063.datum190.exponent Elkies28.K28Q063.datum191.exponent Elkies28.K28Q063.datum192.exponent
    Elkies28.K28Q063.datum190.root Elkies28.K28Q063.datum191.root Elkies28.K28Q063.datum192.root
    42807 42808 42809
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum190 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum190 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum190 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum191 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum191 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum191 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum192 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum192 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum192 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42809, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140809) =
      [(42807, 2), (42808, 2), (42809, 2)])

/-- Fully split scalar CSR row 140810, above 518191. -/
theorem row_140810 : ordinaryPi (FullData.A.row (140810 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 518191) := ⟨Elkies28.K28Q063.datum194.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140810 : Fin 149155) 518191
    Elkies28.K28Q063.datum194.translatedRoot Elkies28.K28Q063.datum195.translatedRoot Elkies28.K28Q063.datum196.translatedRoot
    Elkies28.K28Q063.datum194.exponent Elkies28.K28Q063.datum195.exponent Elkies28.K28Q063.datum196.exponent
    Elkies28.K28Q063.datum194.root Elkies28.K28Q063.datum195.root Elkies28.K28Q063.datum196.root
    42811 42812 42813
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum194 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum194 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum194 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum195 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum195 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum195 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42812, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum196 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum196 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum196 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42813, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140810) =
      [(42811, 2), (42812, 2), (42813, 2)])

/-- Fully split scalar CSR row 140811, above 518249. -/
theorem row_140811 : ordinaryPi (FullData.A.row (140811 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 518249) := ⟨Elkies28.K28Q063.datum200.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140811 : Fin 149155) 518249
    Elkies28.K28Q063.datum200.translatedRoot Elkies28.K28Q063.datum201.translatedRoot Elkies28.K28Q063.datum202.translatedRoot
    Elkies28.K28Q063.datum200.exponent Elkies28.K28Q063.datum201.exponent Elkies28.K28Q063.datum202.exponent
    Elkies28.K28Q063.datum200.root Elkies28.K28Q063.datum201.root Elkies28.K28Q063.datum202.root
    42817 42818 42819
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum200 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum200 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum200 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum201 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum201 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum201 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum202 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum202 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum202 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42819, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140811) =
      [(42817, 2), (42818, 2), (42819, 2)])

/-- Fully split scalar CSR row 140812, above 518291. -/
theorem row_140812 : ordinaryPi (FullData.A.row (140812 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 518291) := ⟨Elkies28.K28Q063.datum203.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140812 : Fin 149155) 518291
    Elkies28.K28Q063.datum203.translatedRoot Elkies28.K28Q063.datum204.translatedRoot Elkies28.K28Q063.datum205.translatedRoot
    Elkies28.K28Q063.datum203.exponent Elkies28.K28Q063.datum204.exponent Elkies28.K28Q063.datum205.exponent
    Elkies28.K28Q063.datum203.root Elkies28.K28Q063.datum204.root Elkies28.K28Q063.datum205.root
    42820 42821 42822
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum203 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum203 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum203 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum204 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum204 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum204 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum205 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum205 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum205 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42822, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140812) =
      [(42820, 2), (42821, 2), (42822, 2)])

/-- Fully split scalar CSR row 140813, above 518389. -/
theorem row_140813 : ordinaryPi (FullData.A.row (140813 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 518389) := ⟨Elkies28.K28Q063.datum211.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140813 : Fin 149155) 518389
    Elkies28.K28Q063.datum211.translatedRoot Elkies28.K28Q063.datum212.translatedRoot Elkies28.K28Q063.datum213.translatedRoot
    Elkies28.K28Q063.datum211.exponent Elkies28.K28Q063.datum212.exponent Elkies28.K28Q063.datum213.exponent
    Elkies28.K28Q063.datum211.root Elkies28.K28Q063.datum212.root Elkies28.K28Q063.datum213.root
    42828 42829 42830
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum211 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum211 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum211 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum212 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum212 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum212 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum213 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum213 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum213 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42830, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140813) =
      [(42828, 2), (42829, 2), (42830, 2)])

/-- Fully split scalar CSR row 140814, above 518521. -/
theorem row_140814 : ordinaryPi (FullData.A.row (140814 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 518521) := ⟨Elkies28.K28Q063.datum220.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140814 : Fin 149155) 518521
    Elkies28.K28Q063.datum220.translatedRoot Elkies28.K28Q063.datum221.translatedRoot Elkies28.K28Q063.datum222.translatedRoot
    Elkies28.K28Q063.datum220.exponent Elkies28.K28Q063.datum221.exponent Elkies28.K28Q063.datum222.exponent
    Elkies28.K28Q063.datum220.root Elkies28.K28Q063.datum221.root Elkies28.K28Q063.datum222.root
    42837 42838 42839
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum220 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum220 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum220 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum221 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum221 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum221 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum222 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum222 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum222 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42839, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140814) =
      [(42837, 2), (42838, 2), (42839, 2)])

/-- Fully split scalar CSR row 140815, above 518543. -/
theorem row_140815 : ordinaryPi (FullData.A.row (140815 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 518543) := ⟨Elkies28.K28Q063.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140815 : Fin 149155) 518543
    Elkies28.K28Q063.datum224.translatedRoot Elkies28.K28Q063.datum225.translatedRoot Elkies28.K28Q063.datum226.translatedRoot
    Elkies28.K28Q063.datum224.exponent Elkies28.K28Q063.datum225.exponent Elkies28.K28Q063.datum226.exponent
    Elkies28.K28Q063.datum224.root Elkies28.K28Q063.datum225.root Elkies28.K28Q063.datum226.root
    42841 42842 42843
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum224 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum224 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum224 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum225 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum225 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum225 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum226 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum226 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum226 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42843, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140815) =
      [(42841, 2), (42842, 2), (42843, 2)])

/-- Fully split scalar CSR row 140816, above 518597. -/
theorem row_140816 : ordinaryPi (FullData.A.row (140816 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 518597) := ⟨Elkies28.K28Q063.datum228.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140816 : Fin 149155) 518597
    Elkies28.K28Q063.datum228.translatedRoot Elkies28.K28Q063.datum229.translatedRoot Elkies28.K28Q063.datum230.translatedRoot
    Elkies28.K28Q063.datum228.exponent Elkies28.K28Q063.datum229.exponent Elkies28.K28Q063.datum230.exponent
    Elkies28.K28Q063.datum228.root Elkies28.K28Q063.datum229.root Elkies28.K28Q063.datum230.root
    42845 42846 42847
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum228 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum228 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum228 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42845, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum229 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum229 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum229 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum230 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum230 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum230 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42847, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140816) =
      [(42845, 2), (42846, 2), (42847, 2)])

/-- Fully split scalar CSR row 140817, above 518761. -/
theorem row_140817 : ordinaryPi (FullData.A.row (140817 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 518761) := ⟨Elkies28.K28Q063.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140817 : Fin 149155) 518761
    Elkies28.K28Q063.datum236.translatedRoot Elkies28.K28Q063.datum237.translatedRoot Elkies28.K28Q063.datum238.translatedRoot
    Elkies28.K28Q063.datum236.exponent Elkies28.K28Q063.datum237.exponent Elkies28.K28Q063.datum238.exponent
    Elkies28.K28Q063.datum236.root Elkies28.K28Q063.datum237.root Elkies28.K28Q063.datum238.root
    42853 42854 42855
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum236 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum236 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum236 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum237 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum237 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum237 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum238 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum238 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum238 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42855, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140817) =
      [(42853, 2), (42854, 2), (42855, 2)])

/-- Fully split scalar CSR row 140818, above 518779. -/
theorem row_140818 : ordinaryPi (FullData.A.row (140818 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 518779) := ⟨Elkies28.K28Q063.datum240.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140818 : Fin 149155) 518779
    Elkies28.K28Q063.datum240.translatedRoot Elkies28.K28Q063.datum241.translatedRoot Elkies28.K28Q063.datum242.translatedRoot
    Elkies28.K28Q063.datum240.exponent Elkies28.K28Q063.datum241.exponent Elkies28.K28Q063.datum242.exponent
    Elkies28.K28Q063.datum240.root Elkies28.K28Q063.datum241.root Elkies28.K28Q063.datum242.root
    42857 42858 42859
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum240 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum240 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum240 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum241 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum241 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum241 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum242 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum242 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum242 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42859, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140818) =
      [(42857, 2), (42858, 2), (42859, 2)])

/-- Fully split scalar CSR row 140819, above 519097. -/
theorem row_140819 : ordinaryPi (FullData.A.row (140819 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 519097) := ⟨Elkies28.K28Q063.datum258.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140819 : Fin 149155) 519097
    Elkies28.K28Q063.datum258.translatedRoot Elkies28.K28Q063.datum259.translatedRoot Elkies28.K28Q063.datum260.translatedRoot
    Elkies28.K28Q063.datum258.exponent Elkies28.K28Q063.datum259.exponent Elkies28.K28Q063.datum260.exponent
    Elkies28.K28Q063.datum258.root Elkies28.K28Q063.datum259.root Elkies28.K28Q063.datum260.root
    42875 42876 42877
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum258 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum258 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum258 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42875, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum259 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum259 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum259 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42876, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum260 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum260 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum260 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42877, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140819) =
      [(42875, 2), (42876, 2), (42877, 2)])

/-- Fully split scalar CSR row 140820, above 519119. -/
theorem row_140820 : ordinaryPi (FullData.A.row (140820 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 519119) := ⟨Elkies28.K28Q063.datum262.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140820 : Fin 149155) 519119
    Elkies28.K28Q063.datum262.translatedRoot Elkies28.K28Q063.datum263.translatedRoot Elkies28.K28Q063.datum264.translatedRoot
    Elkies28.K28Q063.datum262.exponent Elkies28.K28Q063.datum263.exponent Elkies28.K28Q063.datum264.exponent
    Elkies28.K28Q063.datum262.root Elkies28.K28Q063.datum263.root Elkies28.K28Q063.datum264.root
    42879 42880 42881
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum262 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum262 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum262 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum263 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum263 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum263 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum264 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum264 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum264 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42881, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140820) =
      [(42879, 2), (42880, 2), (42881, 2)])

/-- Fully split scalar CSR row 140821, above 519227. -/
theorem row_140821 : ordinaryPi (FullData.A.row (140821 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 519227) := ⟨Elkies28.K28Q063.datum268.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140821 : Fin 149155) 519227
    Elkies28.K28Q063.datum268.translatedRoot Elkies28.K28Q063.datum269.translatedRoot Elkies28.K28Q063.datum270.translatedRoot
    Elkies28.K28Q063.datum268.exponent Elkies28.K28Q063.datum269.exponent Elkies28.K28Q063.datum270.exponent
    Elkies28.K28Q063.datum268.root Elkies28.K28Q063.datum269.root Elkies28.K28Q063.datum270.root
    42885 42886 42887
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum268 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum268 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum268 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum269 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum269 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum269 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42886, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum270 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum270 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum270 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42887, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140821) =
      [(42885, 2), (42886, 2), (42887, 2)])

/-- Fully split scalar CSR row 140822, above 519907. -/
theorem row_140822 : ordinaryPi (FullData.A.row (140822 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 519907) := ⟨Elkies28.K28Q063.datum299.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140822 : Fin 149155) 519907
    Elkies28.K28Q063.datum299.translatedRoot Elkies28.K28Q063.datum300.translatedRoot Elkies28.K28Q063.datum301.translatedRoot
    Elkies28.K28Q063.datum299.exponent Elkies28.K28Q063.datum300.exponent Elkies28.K28Q063.datum301.exponent
    Elkies28.K28Q063.datum299.root Elkies28.K28Q063.datum300.root Elkies28.K28Q063.datum301.root
    42916 42917 42918
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum299 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum299 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum299 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum300 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum300 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum300 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum301 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum301 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum301 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42918, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140822) =
      [(42916, 2), (42917, 2), (42918, 2)])

/-- Fully split scalar CSR row 140823, above 519989. -/
theorem row_140823 : ordinaryPi (FullData.A.row (140823 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 519989) := ⟨Elkies28.K28Q063.datum306.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140823 : Fin 149155) 519989
    Elkies28.K28Q063.datum306.translatedRoot Elkies28.K28Q063.datum307.translatedRoot Elkies28.K28Q063.datum308.translatedRoot
    Elkies28.K28Q063.datum306.exponent Elkies28.K28Q063.datum307.exponent Elkies28.K28Q063.datum308.exponent
    Elkies28.K28Q063.datum306.root Elkies28.K28Q063.datum307.root Elkies28.K28Q063.datum308.root
    42923 42924 42925
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum306 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum306 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum306 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum307 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum307 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum307 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum308 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum308 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum308 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42925, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140823) =
      [(42923, 2), (42924, 2), (42925, 2)])

/-- Fully split scalar CSR row 140824, above 520067. -/
theorem row_140824 : ordinaryPi (FullData.A.row (140824 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 520067) := ⟨Elkies28.K28Q063.datum311.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140824 : Fin 149155) 520067
    Elkies28.K28Q063.datum311.translatedRoot Elkies28.K28Q063.datum312.translatedRoot Elkies28.K28Q063.datum313.translatedRoot
    Elkies28.K28Q063.datum311.exponent Elkies28.K28Q063.datum312.exponent Elkies28.K28Q063.datum313.exponent
    Elkies28.K28Q063.datum311.root Elkies28.K28Q063.datum312.root Elkies28.K28Q063.datum313.root
    42928 42929 42930
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum311 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum311 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum311 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum312 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum312 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum312 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42929, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum313 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum313 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum313 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42930, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140824) =
      [(42928, 2), (42929, 2), (42930, 2)])

/-- Fully split scalar CSR row 140825, above 520103. -/
theorem row_140825 : ordinaryPi (FullData.A.row (140825 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 520103) := ⟨Elkies28.K28Q063.datum314.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140825 : Fin 149155) 520103
    Elkies28.K28Q063.datum314.translatedRoot Elkies28.K28Q063.datum315.translatedRoot Elkies28.K28Q063.datum316.translatedRoot
    Elkies28.K28Q063.datum314.exponent Elkies28.K28Q063.datum315.exponent Elkies28.K28Q063.datum316.exponent
    Elkies28.K28Q063.datum314.root Elkies28.K28Q063.datum315.root Elkies28.K28Q063.datum316.root
    42931 42932 42933
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum314 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum314 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum314 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum315 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum315 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum315 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42932, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum316 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum316 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum316 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42933, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140825) =
      [(42931, 2), (42932, 2), (42933, 2)])

/-- Fully split scalar CSR row 140826, above 520123. -/
theorem row_140826 : ordinaryPi (FullData.A.row (140826 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 520123) := ⟨Elkies28.K28Q063.datum318.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140826 : Fin 149155) 520123
    Elkies28.K28Q063.datum318.translatedRoot Elkies28.K28Q063.datum319.translatedRoot Elkies28.K28Q063.datum320.translatedRoot
    Elkies28.K28Q063.datum318.exponent Elkies28.K28Q063.datum319.exponent Elkies28.K28Q063.datum320.exponent
    Elkies28.K28Q063.datum318.root Elkies28.K28Q063.datum319.root Elkies28.K28Q063.datum320.root
    42935 42936 42937
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum318 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum318 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum318 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum319 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum319 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum319 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42936, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum320 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum320 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum320 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42937, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140826) =
      [(42935, 2), (42936, 2), (42937, 2)])

/-- Fully split scalar CSR row 140827, above 520151. -/
theorem row_140827 : ordinaryPi (FullData.A.row (140827 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 520151) := ⟨Elkies28.K28Q063.datum321.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140827 : Fin 149155) 520151
    Elkies28.K28Q063.datum321.translatedRoot Elkies28.K28Q063.datum322.translatedRoot Elkies28.K28Q063.datum323.translatedRoot
    Elkies28.K28Q063.datum321.exponent Elkies28.K28Q063.datum322.exponent Elkies28.K28Q063.datum323.exponent
    Elkies28.K28Q063.datum321.root Elkies28.K28Q063.datum322.root Elkies28.K28Q063.datum323.root
    42938 42939 42940
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum321 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum321 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum321 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42938, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum322 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum322 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum322 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum323 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum323 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum323 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42940, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140827) =
      [(42938, 2), (42939, 2), (42940, 2)])

/-- Fully split scalar CSR row 140828, above 520193. -/
theorem row_140828 : ordinaryPi (FullData.A.row (140828 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 520193) := ⟨Elkies28.K28Q063.datum324.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140828 : Fin 149155) 520193
    Elkies28.K28Q063.datum324.translatedRoot Elkies28.K28Q063.datum325.translatedRoot Elkies28.K28Q063.datum326.translatedRoot
    Elkies28.K28Q063.datum324.exponent Elkies28.K28Q063.datum325.exponent Elkies28.K28Q063.datum326.exponent
    Elkies28.K28Q063.datum324.root Elkies28.K28Q063.datum325.root Elkies28.K28Q063.datum326.root
    42941 42942 42943
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum324 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum324 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum324 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42941, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum325 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum325 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum325 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42942, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum326 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum326 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum326 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42943, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140828) =
      [(42941, 2), (42942, 2), (42943, 2)])

/-- Fully split scalar CSR row 140829, above 520309. -/
theorem row_140829 : ordinaryPi (FullData.A.row (140829 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 520309) := ⟨Elkies28.K28Q063.datum330.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140829 : Fin 149155) 520309
    Elkies28.K28Q063.datum330.translatedRoot Elkies28.K28Q063.datum331.translatedRoot Elkies28.K28Q063.datum332.translatedRoot
    Elkies28.K28Q063.datum330.exponent Elkies28.K28Q063.datum331.exponent Elkies28.K28Q063.datum332.exponent
    Elkies28.K28Q063.datum330.root Elkies28.K28Q063.datum331.root Elkies28.K28Q063.datum332.root
    42947 42948 42949
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum330 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum330 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum330 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum331 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum331 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum331 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum332 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum332 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum332 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42949, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140829) =
      [(42947, 2), (42948, 2), (42949, 2)])

/-- Fully split scalar CSR row 140830, above 520393. -/
theorem row_140830 : ordinaryPi (FullData.A.row (140830 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 520393) := ⟨Elkies28.K28Q063.datum341.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140830 : Fin 149155) 520393
    Elkies28.K28Q063.datum341.translatedRoot Elkies28.K28Q063.datum342.translatedRoot Elkies28.K28Q063.datum343.translatedRoot
    Elkies28.K28Q063.datum341.exponent Elkies28.K28Q063.datum342.exponent Elkies28.K28Q063.datum343.exponent
    Elkies28.K28Q063.datum341.root Elkies28.K28Q063.datum342.root Elkies28.K28Q063.datum343.root
    42958 42959 42960
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum341 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum341 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum341 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum342 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum342 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum342 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum343 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum343 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum343 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42960, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140830) =
      [(42958, 2), (42959, 2), (42960, 2)])

/-- Fully split scalar CSR row 140831, above 520447. -/
theorem row_140831 : ordinaryPi (FullData.A.row (140831 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 520447) := ⟨Elkies28.K28Q063.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140831 : Fin 149155) 520447
    Elkies28.K28Q063.datum348.translatedRoot Elkies28.K28Q063.datum349.translatedRoot Elkies28.K28Q063.datum350.translatedRoot
    Elkies28.K28Q063.datum348.exponent Elkies28.K28Q063.datum349.exponent Elkies28.K28Q063.datum350.exponent
    Elkies28.K28Q063.datum348.root Elkies28.K28Q063.datum349.root Elkies28.K28Q063.datum350.root
    42965 42966 42967
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum348 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum348 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum348 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum349 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum349 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum349 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum350 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum350 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum350 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42967, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140831) =
      [(42965, 2), (42966, 2), (42967, 2)])

/-- Fully split scalar CSR row 140832, above 520451. -/
theorem row_140832 : ordinaryPi (FullData.A.row (140832 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 520451) := ⟨Elkies28.K28Q063.datum351.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140832 : Fin 149155) 520451
    Elkies28.K28Q063.datum351.translatedRoot Elkies28.K28Q063.datum352.translatedRoot Elkies28.K28Q063.datum353.translatedRoot
    Elkies28.K28Q063.datum351.exponent Elkies28.K28Q063.datum352.exponent Elkies28.K28Q063.datum353.exponent
    Elkies28.K28Q063.datum351.root Elkies28.K28Q063.datum352.root Elkies28.K28Q063.datum353.root
    42968 42969 42970
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum351 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum351 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum351 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum352 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum352 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum352 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum353 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum353 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum353 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42970, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140832) =
      [(42968, 2), (42969, 2), (42970, 2)])

/-- Fully split scalar CSR row 140833, above 520609. -/
theorem row_140833 : ordinaryPi (FullData.A.row (140833 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 520609) := ⟨Elkies28.K28Q063.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140833 : Fin 149155) 520609
    Elkies28.K28Q063.datum359.translatedRoot Elkies28.K28Q063.datum360.translatedRoot Elkies28.K28Q063.datum361.translatedRoot
    Elkies28.K28Q063.datum359.exponent Elkies28.K28Q063.datum360.exponent Elkies28.K28Q063.datum361.exponent
    Elkies28.K28Q063.datum359.root Elkies28.K28Q063.datum360.root Elkies28.K28Q063.datum361.root
    42976 42977 42978
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum359 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum359 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum359 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum360 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum360 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum360 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum361 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum361 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum361 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42978, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140833) =
      [(42976, 2), (42977, 2), (42978, 2)])

/-- Fully split scalar CSR row 140834, above 520747. -/
theorem row_140834 : ordinaryPi (FullData.A.row (140834 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 520747) := ⟨Elkies28.K28Q063.datum368.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140834 : Fin 149155) 520747
    Elkies28.K28Q063.datum368.translatedRoot Elkies28.K28Q063.datum369.translatedRoot Elkies28.K28Q063.datum370.translatedRoot
    Elkies28.K28Q063.datum368.exponent Elkies28.K28Q063.datum369.exponent Elkies28.K28Q063.datum370.exponent
    Elkies28.K28Q063.datum368.root Elkies28.K28Q063.datum369.root Elkies28.K28Q063.datum370.root
    42985 42986 42987
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum368 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum368 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum368 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum369 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum369 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum369 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42986, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum370 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum370 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum370 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42987, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140834) =
      [(42985, 2), (42986, 2), (42987, 2)])

/-- Fully split scalar CSR row 140835, above 520841. -/
theorem row_140835 : ordinaryPi (FullData.A.row (140835 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 520841) := ⟨Elkies28.K28Q063.datum375.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140835 : Fin 149155) 520841
    Elkies28.K28Q063.datum375.translatedRoot Elkies28.K28Q063.datum376.translatedRoot Elkies28.K28Q063.datum377.translatedRoot
    Elkies28.K28Q063.datum375.exponent Elkies28.K28Q063.datum376.exponent Elkies28.K28Q063.datum377.exponent
    Elkies28.K28Q063.datum375.root Elkies28.K28Q063.datum376.root Elkies28.K28Q063.datum377.root
    42992 42993 42994
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum375 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum375 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum375 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum376 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum376 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum376 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum377 ∈ Elkies28.K28C214.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum377 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum377 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨42994, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140835) =
      [(42992, 2), (42993, 2), (42994, 2)])

/-- Fully split scalar CSR row 140836, above 521009. -/
theorem row_140836 : ordinaryPi (FullData.A.row (140836 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 521009) := ⟨Elkies28.K28Q063.datum385.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140836 : Fin 149155) 521009
    Elkies28.K28Q063.datum385.translatedRoot Elkies28.K28Q063.datum386.translatedRoot Elkies28.K28Q063.datum387.translatedRoot
    Elkies28.K28Q063.datum385.exponent Elkies28.K28Q063.datum386.exponent Elkies28.K28Q063.datum387.exponent
    Elkies28.K28Q063.datum385.root Elkies28.K28Q063.datum386.root Elkies28.K28Q063.datum387.root
    43002 43003 43004
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum385 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum385 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum385 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum386 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum386 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum386 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum387 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum387 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum387 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q063.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43004, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140836) =
      [(43002, 2), (43003, 2), (43004, 2)])

/-- Fully split scalar CSR row 140837, above 521399. -/
theorem row_140837 : ordinaryPi (FullData.A.row (140837 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 521399) := ⟨Elkies28.K28Q064.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140837 : Fin 149155) 521399
    Elkies28.K28Q064.datum011.translatedRoot Elkies28.K28Q064.datum012.translatedRoot Elkies28.K28Q064.datum013.translatedRoot
    Elkies28.K28Q064.datum011.exponent Elkies28.K28Q064.datum012.exponent Elkies28.K28Q064.datum013.exponent
    Elkies28.K28Q064.datum011.root Elkies28.K28Q064.datum012.root Elkies28.K28Q064.datum013.root
    43028 43029 43030
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum011 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum011 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum011 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum012 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum012 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum012 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43029, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum013 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum013 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum013 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43030, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140837) =
      [(43028, 2), (43029, 2), (43030, 2)])

/-- Fully split scalar CSR row 140838, above 521471. -/
theorem row_140838 : ordinaryPi (FullData.A.row (140838 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 521471) := ⟨Elkies28.K28Q064.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140838 : Fin 149155) 521471
    Elkies28.K28Q064.datum015.translatedRoot Elkies28.K28Q064.datum016.translatedRoot Elkies28.K28Q064.datum017.translatedRoot
    Elkies28.K28Q064.datum015.exponent Elkies28.K28Q064.datum016.exponent Elkies28.K28Q064.datum017.exponent
    Elkies28.K28Q064.datum015.root Elkies28.K28Q064.datum016.root Elkies28.K28Q064.datum017.root
    43032 43033 43034
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum015 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum015 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum015 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum016 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum016 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum016 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum017 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum017 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum017 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43034, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140838) =
      [(43032, 2), (43033, 2), (43034, 2)])

/-- Fully split scalar CSR row 140839, above 521491. -/
theorem row_140839 : ordinaryPi (FullData.A.row (140839 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 521491) := ⟨Elkies28.K28Q064.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140839 : Fin 149155) 521491
    Elkies28.K28Q064.datum018.translatedRoot Elkies28.K28Q064.datum019.translatedRoot Elkies28.K28Q064.datum020.translatedRoot
    Elkies28.K28Q064.datum018.exponent Elkies28.K28Q064.datum019.exponent Elkies28.K28Q064.datum020.exponent
    Elkies28.K28Q064.datum018.root Elkies28.K28Q064.datum019.root Elkies28.K28Q064.datum020.root
    43035 43036 43037
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum018 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum018 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum018 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43035, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum019 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum019 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum019 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43036, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum020 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum020 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum020 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43037, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140839) =
      [(43035, 2), (43036, 2), (43037, 2)])

/-- Fully split scalar CSR row 140840, above 521557. -/
theorem row_140840 : ordinaryPi (FullData.A.row (140840 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 521557) := ⟨Elkies28.K28Q064.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140840 : Fin 149155) 521557
    Elkies28.K28Q064.datum025.translatedRoot Elkies28.K28Q064.datum026.translatedRoot Elkies28.K28Q064.datum027.translatedRoot
    Elkies28.K28Q064.datum025.exponent Elkies28.K28Q064.datum026.exponent Elkies28.K28Q064.datum027.exponent
    Elkies28.K28Q064.datum025.root Elkies28.K28Q064.datum026.root Elkies28.K28Q064.datum027.root
    43042 43043 43044
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum025 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum025 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum025 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum026 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum026 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum026 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43043, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum027 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum027 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum027 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43044, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140840) =
      [(43042, 2), (43043, 2), (43044, 2)])

/-- Fully split scalar CSR row 140841, above 521567. -/
theorem row_140841 : ordinaryPi (FullData.A.row (140841 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 521567) := ⟨Elkies28.K28Q064.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140841 : Fin 149155) 521567
    Elkies28.K28Q064.datum028.translatedRoot Elkies28.K28Q064.datum029.translatedRoot Elkies28.K28Q064.datum030.translatedRoot
    Elkies28.K28Q064.datum028.exponent Elkies28.K28Q064.datum029.exponent Elkies28.K28Q064.datum030.exponent
    Elkies28.K28Q064.datum028.root Elkies28.K28Q064.datum029.root Elkies28.K28Q064.datum030.root
    43045 43046 43047
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum028 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum028 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum028 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum029 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum029 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum029 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum030 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum030 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum030 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43047, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140841) =
      [(43045, 2), (43046, 2), (43047, 2)])

/-- Fully split scalar CSR row 140842, above 521671. -/
theorem row_140842 : ordinaryPi (FullData.A.row (140842 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 521671) := ⟨Elkies28.K28Q064.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140842 : Fin 149155) 521671
    Elkies28.K28Q064.datum036.translatedRoot Elkies28.K28Q064.datum037.translatedRoot Elkies28.K28Q064.datum038.translatedRoot
    Elkies28.K28Q064.datum036.exponent Elkies28.K28Q064.datum037.exponent Elkies28.K28Q064.datum038.exponent
    Elkies28.K28Q064.datum036.root Elkies28.K28Q064.datum037.root Elkies28.K28Q064.datum038.root
    43053 43054 43055
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum036 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum036 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum036 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum037 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum037 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum037 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43054, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum038 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum038 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum038 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43055, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140842) =
      [(43053, 2), (43054, 2), (43055, 2)])

/-- Fully split scalar CSR row 140843, above 521707. -/
theorem row_140843 : ordinaryPi (FullData.A.row (140843 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 521707) := ⟨Elkies28.K28Q064.datum040.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140843 : Fin 149155) 521707
    Elkies28.K28Q064.datum040.translatedRoot Elkies28.K28Q064.datum041.translatedRoot Elkies28.K28Q064.datum042.translatedRoot
    Elkies28.K28Q064.datum040.exponent Elkies28.K28Q064.datum041.exponent Elkies28.K28Q064.datum042.exponent
    Elkies28.K28Q064.datum040.root Elkies28.K28Q064.datum041.root Elkies28.K28Q064.datum042.root
    43057 43058 43059
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum040 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum040 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum040 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum041 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum041 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum041 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum042 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum042 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum042 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43059, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140843) =
      [(43057, 2), (43058, 2), (43059, 2)])

/-- Fully split scalar CSR row 140844, above 521789. -/
theorem row_140844 : ordinaryPi (FullData.A.row (140844 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 521789) := ⟨Elkies28.K28Q064.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140844 : Fin 149155) 521789
    Elkies28.K28Q064.datum047.translatedRoot Elkies28.K28Q064.datum048.translatedRoot Elkies28.K28Q064.datum049.translatedRoot
    Elkies28.K28Q064.datum047.exponent Elkies28.K28Q064.datum048.exponent Elkies28.K28Q064.datum049.exponent
    Elkies28.K28Q064.datum047.root Elkies28.K28Q064.datum048.root Elkies28.K28Q064.datum049.root
    43064 43065 43066
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum047 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum047 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum047 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum048 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum048 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum048 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum049 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum049 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum049 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43066, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140844) =
      [(43064, 2), (43065, 2), (43066, 2)])

/-- Fully split scalar CSR row 140845, above 521809. -/
theorem row_140845 : ordinaryPi (FullData.A.row (140845 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 521809) := ⟨Elkies28.K28Q064.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140845 : Fin 149155) 521809
    Elkies28.K28Q064.datum051.translatedRoot Elkies28.K28Q064.datum052.translatedRoot Elkies28.K28Q064.datum053.translatedRoot
    Elkies28.K28Q064.datum051.exponent Elkies28.K28Q064.datum052.exponent Elkies28.K28Q064.datum053.exponent
    Elkies28.K28Q064.datum051.root Elkies28.K28Q064.datum052.root Elkies28.K28Q064.datum053.root
    43068 43069 43070
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum051 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum051 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum051 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum052 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum052 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum052 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum053 ∈ Elkies28.K28C215.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum053 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum053 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q064.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨43070, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140845) =
      [(43068, 2), (43069, 2), (43070, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
