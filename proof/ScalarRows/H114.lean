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
/-- Fully split scalar CSR row 145046, above 863393. -/
theorem row_145046 : ordinaryPi (FullData.A.row (145046 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 863393) := ⟨Elkies28.K28Z021.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145046 : Fin 149155) 863393
    Elkies28.K28Z021.datum003.translatedRoot Elkies28.K28Z021.datum004.translatedRoot Elkies28.K28Z021.datum005.translatedRoot
    Elkies28.K28Z021.datum003.exponent Elkies28.K28Z021.datum004.exponent Elkies28.K28Z021.datum005.exponent
    Elkies28.K28Z021.datum003.root Elkies28.K28Z021.datum004.root Elkies28.K28Z021.datum005.root
    68420 68421 68422
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum003 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum003 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum003 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum004 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum004 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum004 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum005 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum005 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum005 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68422, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145046) =
      [(68420, 2), (68421, 2), (68422, 2)])

/-- Fully split scalar CSR row 145047, above 863537. -/
theorem row_145047 : ordinaryPi (FullData.A.row (145047 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 863537) := ⟨Elkies28.K28Z021.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145047 : Fin 149155) 863537
    Elkies28.K28Z021.datum009.translatedRoot Elkies28.K28Z021.datum010.translatedRoot Elkies28.K28Z021.datum011.translatedRoot
    Elkies28.K28Z021.datum009.exponent Elkies28.K28Z021.datum010.exponent Elkies28.K28Z021.datum011.exponent
    Elkies28.K28Z021.datum009.root Elkies28.K28Z021.datum010.root Elkies28.K28Z021.datum011.root
    68426 68427 68428
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum009 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum009 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum009 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum010 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum010 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum010 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum011 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum011 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum011 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68428, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145047) =
      [(68426, 2), (68427, 2), (68428, 2)])

/-- Fully split scalar CSR row 145048, above 863689. -/
theorem row_145048 : ordinaryPi (FullData.A.row (145048 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 863689) := ⟨Elkies28.K28Z021.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145048 : Fin 149155) 863689
    Elkies28.K28Z021.datum014.translatedRoot Elkies28.K28Z021.datum015.translatedRoot Elkies28.K28Z021.datum016.translatedRoot
    Elkies28.K28Z021.datum014.exponent Elkies28.K28Z021.datum015.exponent Elkies28.K28Z021.datum016.exponent
    Elkies28.K28Z021.datum014.root Elkies28.K28Z021.datum015.root Elkies28.K28Z021.datum016.root
    68431 68432 68433
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum014 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum014 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum014 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum015 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum015 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum015 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum016 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum016 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum016 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68433, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145048) =
      [(68431, 2), (68432, 2), (68433, 2)])

/-- Fully split scalar CSR row 145049, above 863771. -/
theorem row_145049 : ordinaryPi (FullData.A.row (145049 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 863771) := ⟨Elkies28.K28Z021.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145049 : Fin 149155) 863771
    Elkies28.K28Z021.datum019.translatedRoot Elkies28.K28Z021.datum020.translatedRoot Elkies28.K28Z021.datum021.translatedRoot
    Elkies28.K28Z021.datum019.exponent Elkies28.K28Z021.datum020.exponent Elkies28.K28Z021.datum021.exponent
    Elkies28.K28Z021.datum019.root Elkies28.K28Z021.datum020.root Elkies28.K28Z021.datum021.root
    68436 68437 68438
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum019 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum019 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum019 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum020 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum020 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum020 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum021 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum021 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum021 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68438, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145049) =
      [(68436, 2), (68437, 2), (68438, 2)])

/-- Fully split scalar CSR row 145050, above 863833. -/
theorem row_145050 : ordinaryPi (FullData.A.row (145050 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 863833) := ⟨Elkies28.K28Z021.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145050 : Fin 149155) 863833
    Elkies28.K28Z021.datum025.translatedRoot Elkies28.K28Z021.datum026.translatedRoot Elkies28.K28Z021.datum027.translatedRoot
    Elkies28.K28Z021.datum025.exponent Elkies28.K28Z021.datum026.exponent Elkies28.K28Z021.datum027.exponent
    Elkies28.K28Z021.datum025.root Elkies28.K28Z021.datum026.root Elkies28.K28Z021.datum027.root
    68442 68443 68444
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum025 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum025 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum025 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum026 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum026 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum026 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum027 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum027 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum027 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68444, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145050) =
      [(68442, 2), (68443, 2), (68444, 2)])

/-- Fully split scalar CSR row 145051, above 863909. -/
theorem row_145051 : ordinaryPi (FullData.A.row (145051 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 863909) := ⟨Elkies28.K28Z021.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145051 : Fin 149155) 863909
    Elkies28.K28Z021.datum033.translatedRoot Elkies28.K28Z021.datum034.translatedRoot Elkies28.K28Z021.datum035.translatedRoot
    Elkies28.K28Z021.datum033.exponent Elkies28.K28Z021.datum034.exponent Elkies28.K28Z021.datum035.exponent
    Elkies28.K28Z021.datum033.root Elkies28.K28Z021.datum034.root Elkies28.K28Z021.datum035.root
    68450 68451 68452
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum033 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum033 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum033 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum034 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum034 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum034 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum035 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum035 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum035 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68452, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145051) =
      [(68450, 2), (68451, 2), (68452, 2)])

/-- Fully split scalar CSR row 145052, above 863959. -/
theorem row_145052 : ordinaryPi (FullData.A.row (145052 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 863959) := ⟨Elkies28.K28Z021.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145052 : Fin 149155) 863959
    Elkies28.K28Z021.datum038.translatedRoot Elkies28.K28Z021.datum039.translatedRoot Elkies28.K28Z021.datum040.translatedRoot
    Elkies28.K28Z021.datum038.exponent Elkies28.K28Z021.datum039.exponent Elkies28.K28Z021.datum040.exponent
    Elkies28.K28Z021.datum038.root Elkies28.K28Z021.datum039.root Elkies28.K28Z021.datum040.root
    68455 68456 68457
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum038 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum038 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum038 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum039 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum039 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum039 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum040 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum040 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum040 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68457, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145052) =
      [(68455, 2), (68456, 2), (68457, 2)])

/-- Fully split scalar CSR row 145053, above 863983. -/
theorem row_145053 : ordinaryPi (FullData.A.row (145053 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 863983) := ⟨Elkies28.K28Z021.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145053 : Fin 149155) 863983
    Elkies28.K28Z021.datum041.translatedRoot Elkies28.K28Z021.datum042.translatedRoot Elkies28.K28Z021.datum043.translatedRoot
    Elkies28.K28Z021.datum041.exponent Elkies28.K28Z021.datum042.exponent Elkies28.K28Z021.datum043.exponent
    Elkies28.K28Z021.datum041.root Elkies28.K28Z021.datum042.root Elkies28.K28Z021.datum043.root
    68458 68459 68460
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum041 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum041 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum041 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum042 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum042 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum042 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum043 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum043 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum043 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68460, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145053) =
      [(68458, 2), (68459, 2), (68460, 2)])

/-- Fully split scalar CSR row 145054, above 864047. -/
theorem row_145054 : ordinaryPi (FullData.A.row (145054 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 864047) := ⟨Elkies28.K28Z021.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145054 : Fin 149155) 864047
    Elkies28.K28Z021.datum047.translatedRoot Elkies28.K28Z021.datum048.translatedRoot Elkies28.K28Z021.datum049.translatedRoot
    Elkies28.K28Z021.datum047.exponent Elkies28.K28Z021.datum048.exponent Elkies28.K28Z021.datum049.exponent
    Elkies28.K28Z021.datum047.root Elkies28.K28Z021.datum048.root Elkies28.K28Z021.datum049.root
    68464 68465 68466
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum047 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum047 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum047 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum048 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum048 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum048 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum049 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum049 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum049 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68466, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145054) =
      [(68464, 2), (68465, 2), (68466, 2)])

/-- Fully split scalar CSR row 145055, above 864049. -/
theorem row_145055 : ordinaryPi (FullData.A.row (145055 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 864049) := ⟨Elkies28.K28Z021.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145055 : Fin 149155) 864049
    Elkies28.K28Z021.datum050.translatedRoot Elkies28.K28Z021.datum051.translatedRoot Elkies28.K28Z021.datum052.translatedRoot
    Elkies28.K28Z021.datum050.exponent Elkies28.K28Z021.datum051.exponent Elkies28.K28Z021.datum052.exponent
    Elkies28.K28Z021.datum050.root Elkies28.K28Z021.datum051.root Elkies28.K28Z021.datum052.root
    68467 68468 68469
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum050 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum050 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum050 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum051 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum051 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum051 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum052 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum052 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum052 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68469, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145055) =
      [(68467, 2), (68468, 2), (68469, 2)])

/-- Fully split scalar CSR row 145056, above 864131. -/
theorem row_145056 : ordinaryPi (FullData.A.row (145056 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 864131) := ⟨Elkies28.K28Z021.datum060.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145056 : Fin 149155) 864131
    Elkies28.K28Z021.datum060.translatedRoot Elkies28.K28Z021.datum061.translatedRoot Elkies28.K28Z021.datum062.translatedRoot
    Elkies28.K28Z021.datum060.exponent Elkies28.K28Z021.datum061.exponent Elkies28.K28Z021.datum062.exponent
    Elkies28.K28Z021.datum060.root Elkies28.K28Z021.datum061.root Elkies28.K28Z021.datum062.root
    68477 68478 68479
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum060 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum060 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum060 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68477, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum061 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum061 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum061 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum062 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum062 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum062 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68479, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145056) =
      [(68477, 2), (68478, 2), (68479, 2)])

/-- Fully split scalar CSR row 145057, above 864379. -/
theorem row_145057 : ordinaryPi (FullData.A.row (145057 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 864379) := ⟨Elkies28.K28Z021.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145057 : Fin 149155) 864379
    Elkies28.K28Z021.datum079.translatedRoot Elkies28.K28Z021.datum080.translatedRoot Elkies28.K28Z021.datum081.translatedRoot
    Elkies28.K28Z021.datum079.exponent Elkies28.K28Z021.datum080.exponent Elkies28.K28Z021.datum081.exponent
    Elkies28.K28Z021.datum079.root Elkies28.K28Z021.datum080.root Elkies28.K28Z021.datum081.root
    68496 68497 68498
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum079 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum079 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum079 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum080 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum080 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum080 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68497, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum081 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum081 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum081 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68498, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145057) =
      [(68496, 2), (68497, 2), (68498, 2)])

/-- Fully split scalar CSR row 145058, above 864691. -/
theorem row_145058 : ordinaryPi (FullData.A.row (145058 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 864691) := ⟨Elkies28.K28Z021.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145058 : Fin 149155) 864691
    Elkies28.K28Z021.datum094.translatedRoot Elkies28.K28Z021.datum095.translatedRoot Elkies28.K28Z021.datum096.translatedRoot
    Elkies28.K28Z021.datum094.exponent Elkies28.K28Z021.datum095.exponent Elkies28.K28Z021.datum096.exponent
    Elkies28.K28Z021.datum094.root Elkies28.K28Z021.datum095.root Elkies28.K28Z021.datum096.root
    68511 68512 68513
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum094 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum094 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum094 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum095 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum095 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum095 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum096 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum096 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum096 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68513, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145058) =
      [(68511, 2), (68512, 2), (68513, 2)])

/-- Fully split scalar CSR row 145059, above 864707. -/
theorem row_145059 : ordinaryPi (FullData.A.row (145059 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 864707) := ⟨Elkies28.K28Z021.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145059 : Fin 149155) 864707
    Elkies28.K28Z021.datum097.translatedRoot Elkies28.K28Z021.datum098.translatedRoot Elkies28.K28Z021.datum099.translatedRoot
    Elkies28.K28Z021.datum097.exponent Elkies28.K28Z021.datum098.exponent Elkies28.K28Z021.datum099.exponent
    Elkies28.K28Z021.datum097.root Elkies28.K28Z021.datum098.root Elkies28.K28Z021.datum099.root
    68514 68515 68516
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum097 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum097 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum097 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum098 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum098 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum098 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum099 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum099 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum099 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68516, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145059) =
      [(68514, 2), (68515, 2), (68516, 2)])

/-- Fully split scalar CSR row 145060, above 864757. -/
theorem row_145060 : ordinaryPi (FullData.A.row (145060 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 864757) := ⟨Elkies28.K28Z021.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145060 : Fin 149155) 864757
    Elkies28.K28Z021.datum101.translatedRoot Elkies28.K28Z021.datum102.translatedRoot Elkies28.K28Z021.datum103.translatedRoot
    Elkies28.K28Z021.datum101.exponent Elkies28.K28Z021.datum102.exponent Elkies28.K28Z021.datum103.exponent
    Elkies28.K28Z021.datum101.root Elkies28.K28Z021.datum102.root Elkies28.K28Z021.datum103.root
    68518 68519 68520
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum101 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum101 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum101 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum102 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum102 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum102 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68519, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum103 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum103 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum103 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68520, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145060) =
      [(68518, 2), (68519, 2), (68520, 2)])

/-- Fully split scalar CSR row 145061, above 864911. -/
theorem row_145061 : ordinaryPi (FullData.A.row (145061 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 864911) := ⟨Elkies28.K28Z021.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145061 : Fin 149155) 864911
    Elkies28.K28Z021.datum108.translatedRoot Elkies28.K28Z021.datum109.translatedRoot Elkies28.K28Z021.datum110.translatedRoot
    Elkies28.K28Z021.datum108.exponent Elkies28.K28Z021.datum109.exponent Elkies28.K28Z021.datum110.exponent
    Elkies28.K28Z021.datum108.root Elkies28.K28Z021.datum109.root Elkies28.K28Z021.datum110.root
    68525 68526 68527
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum108 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum108 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum108 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum109 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum109 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum109 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum110 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum110 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum110 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68527, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145061) =
      [(68525, 2), (68526, 2), (68527, 2)])

/-- Fully split scalar CSR row 145062, above 865057. -/
theorem row_145062 : ordinaryPi (FullData.A.row (145062 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 865057) := ⟨Elkies28.K28Z021.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145062 : Fin 149155) 865057
    Elkies28.K28Z021.datum118.translatedRoot Elkies28.K28Z021.datum119.translatedRoot Elkies28.K28Z021.datum120.translatedRoot
    Elkies28.K28Z021.datum118.exponent Elkies28.K28Z021.datum119.exponent Elkies28.K28Z021.datum120.exponent
    Elkies28.K28Z021.datum118.root Elkies28.K28Z021.datum119.root Elkies28.K28Z021.datum120.root
    68535 68536 68537
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum118 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum118 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum118 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum119 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum119 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum119 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum120 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum120 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum120 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68537, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145062) =
      [(68535, 2), (68536, 2), (68537, 2)])

/-- Fully split scalar CSR row 145063, above 865177. -/
theorem row_145063 : ordinaryPi (FullData.A.row (145063 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 865177) := ⟨Elkies28.K28Z021.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145063 : Fin 149155) 865177
    Elkies28.K28Z021.datum126.translatedRoot Elkies28.K28Z021.datum127.translatedRoot Elkies28.K28Z021.datum128.translatedRoot
    Elkies28.K28Z021.datum126.exponent Elkies28.K28Z021.datum127.exponent Elkies28.K28Z021.datum128.exponent
    Elkies28.K28Z021.datum126.root Elkies28.K28Z021.datum127.root Elkies28.K28Z021.datum128.root
    68543 68544 68545
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum126 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum126 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum126 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum127 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum127 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum127 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum128 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum128 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum128 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68545, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145063) =
      [(68543, 2), (68544, 2), (68545, 2)])

/-- Fully split scalar CSR row 145064, above 865217. -/
theorem row_145064 : ordinaryPi (FullData.A.row (145064 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 865217) := ⟨Elkies28.K28Z021.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145064 : Fin 149155) 865217
    Elkies28.K28Z021.datum131.translatedRoot Elkies28.K28Z021.datum132.translatedRoot Elkies28.K28Z021.datum133.translatedRoot
    Elkies28.K28Z021.datum131.exponent Elkies28.K28Z021.datum132.exponent Elkies28.K28Z021.datum133.exponent
    Elkies28.K28Z021.datum131.root Elkies28.K28Z021.datum132.root Elkies28.K28Z021.datum133.root
    68548 68549 68550
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum131 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum131 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum131 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum132 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum132 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum132 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum133 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum133 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum133 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68550, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145064) =
      [(68548, 2), (68549, 2), (68550, 2)])

/-- Fully split scalar CSR row 145065, above 865253. -/
theorem row_145065 : ordinaryPi (FullData.A.row (145065 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 865253) := ⟨Elkies28.K28Z021.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145065 : Fin 149155) 865253
    Elkies28.K28Z021.datum135.translatedRoot Elkies28.K28Z021.datum136.translatedRoot Elkies28.K28Z021.datum137.translatedRoot
    Elkies28.K28Z021.datum135.exponent Elkies28.K28Z021.datum136.exponent Elkies28.K28Z021.datum137.exponent
    Elkies28.K28Z021.datum135.root Elkies28.K28Z021.datum136.root Elkies28.K28Z021.datum137.root
    68552 68553 68554
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum135 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum135 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum135 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum136 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum136 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum136 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum137 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum137 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum137 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68554, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145065) =
      [(68552, 2), (68553, 2), (68554, 2)])

/-- Fully split scalar CSR row 145066, above 865301. -/
theorem row_145066 : ordinaryPi (FullData.A.row (145066 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 865301) := ⟨Elkies28.K28Z021.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145066 : Fin 149155) 865301
    Elkies28.K28Z021.datum140.translatedRoot Elkies28.K28Z021.datum141.translatedRoot Elkies28.K28Z021.datum142.translatedRoot
    Elkies28.K28Z021.datum140.exponent Elkies28.K28Z021.datum141.exponent Elkies28.K28Z021.datum142.exponent
    Elkies28.K28Z021.datum140.root Elkies28.K28Z021.datum141.root Elkies28.K28Z021.datum142.root
    68557 68558 68559
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum140 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum140 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum140 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum141 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum141 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum141 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum142 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum142 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum142 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68559, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145066) =
      [(68557, 2), (68558, 2), (68559, 2)])

/-- Fully split scalar CSR row 145067, above 865327. -/
theorem row_145067 : ordinaryPi (FullData.A.row (145067 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 865327) := ⟨Elkies28.K28Z021.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145067 : Fin 149155) 865327
    Elkies28.K28Z021.datum144.translatedRoot Elkies28.K28Z021.datum145.translatedRoot Elkies28.K28Z021.datum146.translatedRoot
    Elkies28.K28Z021.datum144.exponent Elkies28.K28Z021.datum145.exponent Elkies28.K28Z021.datum146.exponent
    Elkies28.K28Z021.datum144.root Elkies28.K28Z021.datum145.root Elkies28.K28Z021.datum146.root
    68561 68562 68563
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum144 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum144 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum144 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum145 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum145 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum145 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum146 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum146 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum146 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68563, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145067) =
      [(68561, 2), (68562, 2), (68563, 2)])

/-- Fully split scalar CSR row 145068, above 865379. -/
theorem row_145068 : ordinaryPi (FullData.A.row (145068 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 865379) := ⟨Elkies28.K28Z021.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145068 : Fin 149155) 865379
    Elkies28.K28Z021.datum151.translatedRoot Elkies28.K28Z021.datum152.translatedRoot Elkies28.K28Z021.datum153.translatedRoot
    Elkies28.K28Z021.datum151.exponent Elkies28.K28Z021.datum152.exponent Elkies28.K28Z021.datum153.exponent
    Elkies28.K28Z021.datum151.root Elkies28.K28Z021.datum152.root Elkies28.K28Z021.datum153.root
    68568 68569 68570
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum151 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum151 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum151 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum152 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum152 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum152 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum153 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum153 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum153 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68570, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145068) =
      [(68568, 2), (68569, 2), (68570, 2)])

/-- Fully split scalar CSR row 145069, above 865409. -/
theorem row_145069 : ordinaryPi (FullData.A.row (145069 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 865409) := ⟨Elkies28.K28Z021.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145069 : Fin 149155) 865409
    Elkies28.K28Z021.datum154.translatedRoot Elkies28.K28Z021.datum155.translatedRoot Elkies28.K28Z021.datum156.translatedRoot
    Elkies28.K28Z021.datum154.exponent Elkies28.K28Z021.datum155.exponent Elkies28.K28Z021.datum156.exponent
    Elkies28.K28Z021.datum154.root Elkies28.K28Z021.datum155.root Elkies28.K28Z021.datum156.root
    68571 68572 68573
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum154 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum154 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum154 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum155 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum155 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum155 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum156 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum156 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum156 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68573, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145069) =
      [(68571, 2), (68572, 2), (68573, 2)])

/-- Fully split scalar CSR row 145070, above 865577. -/
theorem row_145070 : ordinaryPi (FullData.A.row (145070 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 865577) := ⟨Elkies28.K28Z021.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145070 : Fin 149155) 865577
    Elkies28.K28Z021.datum159.translatedRoot Elkies28.K28Z021.datum160.translatedRoot Elkies28.K28Z021.datum161.translatedRoot
    Elkies28.K28Z021.datum159.exponent Elkies28.K28Z021.datum160.exponent Elkies28.K28Z021.datum161.exponent
    Elkies28.K28Z021.datum159.root Elkies28.K28Z021.datum160.root Elkies28.K28Z021.datum161.root
    68576 68577 68578
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum159 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum159 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum159 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum160 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum160 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum160 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum161 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum161 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum161 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68578, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145070) =
      [(68576, 2), (68577, 2), (68578, 2)])

/-- Fully split scalar CSR row 145071, above 865597. -/
theorem row_145071 : ordinaryPi (FullData.A.row (145071 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 865597) := ⟨Elkies28.K28Z021.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145071 : Fin 149155) 865597
    Elkies28.K28Z021.datum163.translatedRoot Elkies28.K28Z021.datum164.translatedRoot Elkies28.K28Z021.datum165.translatedRoot
    Elkies28.K28Z021.datum163.exponent Elkies28.K28Z021.datum164.exponent Elkies28.K28Z021.datum165.exponent
    Elkies28.K28Z021.datum163.root Elkies28.K28Z021.datum164.root Elkies28.K28Z021.datum165.root
    68580 68581 68582
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum163 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum163 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum163 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum164 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum164 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum164 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum165 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum165 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum165 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68582, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145071) =
      [(68580, 2), (68581, 2), (68582, 2)])

/-- Fully split scalar CSR row 145072, above 865637. -/
theorem row_145072 : ordinaryPi (FullData.A.row (145072 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 865637) := ⟨Elkies28.K28Z021.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145072 : Fin 149155) 865637
    Elkies28.K28Z021.datum167.translatedRoot Elkies28.K28Z021.datum168.translatedRoot Elkies28.K28Z021.datum169.translatedRoot
    Elkies28.K28Z021.datum167.exponent Elkies28.K28Z021.datum168.exponent Elkies28.K28Z021.datum169.exponent
    Elkies28.K28Z021.datum167.root Elkies28.K28Z021.datum168.root Elkies28.K28Z021.datum169.root
    68584 68585 68586
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum167 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum167 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum167 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68584, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum168 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum168 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum168 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum169 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum169 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum169 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68586, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145072) =
      [(68584, 2), (68585, 2), (68586, 2)])

/-- Fully split scalar CSR row 145073, above 865661. -/
theorem row_145073 : ordinaryPi (FullData.A.row (145073 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 865661) := ⟨Elkies28.K28Z021.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145073 : Fin 149155) 865661
    Elkies28.K28Z021.datum171.translatedRoot Elkies28.K28Z021.datum172.translatedRoot Elkies28.K28Z021.datum173.translatedRoot
    Elkies28.K28Z021.datum171.exponent Elkies28.K28Z021.datum172.exponent Elkies28.K28Z021.datum173.exponent
    Elkies28.K28Z021.datum171.root Elkies28.K28Z021.datum172.root Elkies28.K28Z021.datum173.root
    68588 68589 68590
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum171 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum171 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum171 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68588, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum172 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum172 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum172 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum173 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum173 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum173 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68590, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145073) =
      [(68588, 2), (68589, 2), (68590, 2)])

/-- Fully split scalar CSR row 145074, above 865771. -/
theorem row_145074 : ordinaryPi (FullData.A.row (145074 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 865771) := ⟨Elkies28.K28Z021.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145074 : Fin 149155) 865771
    Elkies28.K28Z021.datum178.translatedRoot Elkies28.K28Z021.datum179.translatedRoot Elkies28.K28Z021.datum180.translatedRoot
    Elkies28.K28Z021.datum178.exponent Elkies28.K28Z021.datum179.exponent Elkies28.K28Z021.datum180.exponent
    Elkies28.K28Z021.datum178.root Elkies28.K28Z021.datum179.root Elkies28.K28Z021.datum180.root
    68595 68596 68597
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum178 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum178 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum178 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum179 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum179 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum179 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum180 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum180 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum180 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68597, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145074) =
      [(68595, 2), (68596, 2), (68597, 2)])

/-- Fully split scalar CSR row 145075, above 865783. -/
theorem row_145075 : ordinaryPi (FullData.A.row (145075 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 865783) := ⟨Elkies28.K28Z021.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145075 : Fin 149155) 865783
    Elkies28.K28Z021.datum181.translatedRoot Elkies28.K28Z021.datum182.translatedRoot Elkies28.K28Z021.datum183.translatedRoot
    Elkies28.K28Z021.datum181.exponent Elkies28.K28Z021.datum182.exponent Elkies28.K28Z021.datum183.exponent
    Elkies28.K28Z021.datum181.root Elkies28.K28Z021.datum182.root Elkies28.K28Z021.datum183.root
    68598 68599 68600
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum181 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum181 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum181 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum182 ∈ Elkies28.K28C342.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum182 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum182 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum183 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum183 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum183 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68600, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145075) =
      [(68598, 2), (68599, 2), (68600, 2)])

/-- Fully split scalar CSR row 145076, above 865817. -/
theorem row_145076 : ordinaryPi (FullData.A.row (145076 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 865817) := ⟨Elkies28.K28Z021.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145076 : Fin 149155) 865817
    Elkies28.K28Z021.datum185.translatedRoot Elkies28.K28Z021.datum186.translatedRoot Elkies28.K28Z021.datum187.translatedRoot
    Elkies28.K28Z021.datum185.exponent Elkies28.K28Z021.datum186.exponent Elkies28.K28Z021.datum187.exponent
    Elkies28.K28Z021.datum185.root Elkies28.K28Z021.datum186.root Elkies28.K28Z021.datum187.root
    68602 68603 68604
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum185 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum185 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum185 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum186 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum186 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum186 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum187 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum187 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum187 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68604, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145076) =
      [(68602, 2), (68603, 2), (68604, 2)])

/-- Fully split scalar CSR row 145077, above 865993. -/
theorem row_145077 : ordinaryPi (FullData.A.row (145077 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 865993) := ⟨Elkies28.K28Z021.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145077 : Fin 149155) 865993
    Elkies28.K28Z021.datum193.translatedRoot Elkies28.K28Z021.datum194.translatedRoot Elkies28.K28Z021.datum195.translatedRoot
    Elkies28.K28Z021.datum193.exponent Elkies28.K28Z021.datum194.exponent Elkies28.K28Z021.datum195.exponent
    Elkies28.K28Z021.datum193.root Elkies28.K28Z021.datum194.root Elkies28.K28Z021.datum195.root
    68610 68611 68612
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum193 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum193 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum193 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68610, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum194 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum194 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum194 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68611, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum195 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum195 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum195 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68612, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145077) =
      [(68610, 2), (68611, 2), (68612, 2)])

/-- Fully split scalar CSR row 145078, above 866011. -/
theorem row_145078 : ordinaryPi (FullData.A.row (145078 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 866011) := ⟨Elkies28.K28Z021.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145078 : Fin 149155) 866011
    Elkies28.K28Z021.datum197.translatedRoot Elkies28.K28Z021.datum198.translatedRoot Elkies28.K28Z021.datum199.translatedRoot
    Elkies28.K28Z021.datum197.exponent Elkies28.K28Z021.datum198.exponent Elkies28.K28Z021.datum199.exponent
    Elkies28.K28Z021.datum197.root Elkies28.K28Z021.datum198.root Elkies28.K28Z021.datum199.root
    68614 68615 68616
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum197 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum197 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum197 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum198 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum198 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum198 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum199 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum199 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum199 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68616, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145078) =
      [(68614, 2), (68615, 2), (68616, 2)])

/-- Fully split scalar CSR row 145079, above 866093. -/
theorem row_145079 : ordinaryPi (FullData.A.row (145079 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 866093) := ⟨Elkies28.K28Z021.datum203.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145079 : Fin 149155) 866093
    Elkies28.K28Z021.datum203.translatedRoot Elkies28.K28Z021.datum204.translatedRoot Elkies28.K28Z021.datum205.translatedRoot
    Elkies28.K28Z021.datum203.exponent Elkies28.K28Z021.datum204.exponent Elkies28.K28Z021.datum205.exponent
    Elkies28.K28Z021.datum203.root Elkies28.K28Z021.datum204.root Elkies28.K28Z021.datum205.root
    68620 68621 68622
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum203 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum203 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum203 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum204 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum204 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum204 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum205 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum205 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum205 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68622, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145079) =
      [(68620, 2), (68621, 2), (68622, 2)])

/-- Fully split scalar CSR row 145080, above 866279. -/
theorem row_145080 : ordinaryPi (FullData.A.row (145080 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 866279) := ⟨Elkies28.K28Z021.datum212.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145080 : Fin 149155) 866279
    Elkies28.K28Z021.datum212.translatedRoot Elkies28.K28Z021.datum213.translatedRoot Elkies28.K28Z021.datum214.translatedRoot
    Elkies28.K28Z021.datum212.exponent Elkies28.K28Z021.datum213.exponent Elkies28.K28Z021.datum214.exponent
    Elkies28.K28Z021.datum212.root Elkies28.K28Z021.datum213.root Elkies28.K28Z021.datum214.root
    68629 68630 68631
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum212 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum212 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum212 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum213 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum213 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum213 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum214 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum214 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum214 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68631, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145080) =
      [(68629, 2), (68630, 2), (68631, 2)])

/-- Fully split scalar CSR row 145081, above 866471. -/
theorem row_145081 : ordinaryPi (FullData.A.row (145081 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 866471) := ⟨Elkies28.K28Z021.datum221.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145081 : Fin 149155) 866471
    Elkies28.K28Z021.datum221.translatedRoot Elkies28.K28Z021.datum222.translatedRoot Elkies28.K28Z021.datum223.translatedRoot
    Elkies28.K28Z021.datum221.exponent Elkies28.K28Z021.datum222.exponent Elkies28.K28Z021.datum223.exponent
    Elkies28.K28Z021.datum221.root Elkies28.K28Z021.datum222.root Elkies28.K28Z021.datum223.root
    68638 68639 68640
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum221 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum221 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum221 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum222 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum222 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum222 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum223 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum223 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum223 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68640, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145081) =
      [(68638, 2), (68639, 2), (68640, 2)])

/-- Fully split scalar CSR row 145082, above 866519. -/
theorem row_145082 : ordinaryPi (FullData.A.row (145082 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 866519) := ⟨Elkies28.K28Z021.datum225.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145082 : Fin 149155) 866519
    Elkies28.K28Z021.datum225.translatedRoot Elkies28.K28Z021.datum226.translatedRoot Elkies28.K28Z021.datum227.translatedRoot
    Elkies28.K28Z021.datum225.exponent Elkies28.K28Z021.datum226.exponent Elkies28.K28Z021.datum227.exponent
    Elkies28.K28Z021.datum225.root Elkies28.K28Z021.datum226.root Elkies28.K28Z021.datum227.root
    68642 68643 68644
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum225 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum225 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum225 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum226 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum226 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum226 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum227 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum227 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum227 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68644, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145082) =
      [(68642, 2), (68643, 2), (68644, 2)])

/-- Fully split scalar CSR row 145083, above 866743. -/
theorem row_145083 : ordinaryPi (FullData.A.row (145083 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 866743) := ⟨Elkies28.K28Z021.datum238.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145083 : Fin 149155) 866743
    Elkies28.K28Z021.datum238.translatedRoot Elkies28.K28Z021.datum239.translatedRoot Elkies28.K28Z021.datum240.translatedRoot
    Elkies28.K28Z021.datum238.exponent Elkies28.K28Z021.datum239.exponent Elkies28.K28Z021.datum240.exponent
    Elkies28.K28Z021.datum238.root Elkies28.K28Z021.datum239.root Elkies28.K28Z021.datum240.root
    68655 68656 68657
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum238 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum238 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum238 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68655, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum239 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum239 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum239 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68656, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum240 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum240 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum240 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68657, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145083) =
      [(68655, 2), (68656, 2), (68657, 2)])

/-- Fully split scalar CSR row 145084, above 866777. -/
theorem row_145084 : ordinaryPi (FullData.A.row (145084 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 866777) := ⟨Elkies28.K28Z021.datum242.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145084 : Fin 149155) 866777
    Elkies28.K28Z021.datum242.translatedRoot Elkies28.K28Z021.datum243.translatedRoot Elkies28.K28Z021.datum244.translatedRoot
    Elkies28.K28Z021.datum242.exponent Elkies28.K28Z021.datum243.exponent Elkies28.K28Z021.datum244.exponent
    Elkies28.K28Z021.datum242.root Elkies28.K28Z021.datum243.root Elkies28.K28Z021.datum244.root
    68659 68660 68661
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum242 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum242 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum242 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum243 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum243 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum243 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum244 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum244 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum244 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68661, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145084) =
      [(68659, 2), (68660, 2), (68661, 2)])

/-- Fully split scalar CSR row 145085, above 866843. -/
theorem row_145085 : ordinaryPi (FullData.A.row (145085 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 866843) := ⟨Elkies28.K28Z021.datum246.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145085 : Fin 149155) 866843
    Elkies28.K28Z021.datum246.translatedRoot Elkies28.K28Z021.datum247.translatedRoot Elkies28.K28Z021.datum248.translatedRoot
    Elkies28.K28Z021.datum246.exponent Elkies28.K28Z021.datum247.exponent Elkies28.K28Z021.datum248.exponent
    Elkies28.K28Z021.datum246.root Elkies28.K28Z021.datum247.root Elkies28.K28Z021.datum248.root
    68663 68664 68665
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum246 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum246 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum246 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum247 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum247 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum247 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum248 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum248 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum248 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68665, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145085) =
      [(68663, 2), (68664, 2), (68665, 2)])

/-- Fully split scalar CSR row 145086, above 866963. -/
theorem row_145086 : ordinaryPi (FullData.A.row (145086 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 866963) := ⟨Elkies28.K28Z021.datum255.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145086 : Fin 149155) 866963
    Elkies28.K28Z021.datum255.translatedRoot Elkies28.K28Z021.datum256.translatedRoot Elkies28.K28Z021.datum257.translatedRoot
    Elkies28.K28Z021.datum255.exponent Elkies28.K28Z021.datum256.exponent Elkies28.K28Z021.datum257.exponent
    Elkies28.K28Z021.datum255.root Elkies28.K28Z021.datum256.root Elkies28.K28Z021.datum257.root
    68672 68673 68674
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum255 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum255 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum255 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum256 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum256 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum256 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum257 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum257 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum257 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68674, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145086) =
      [(68672, 2), (68673, 2), (68674, 2)])

/-- Fully split scalar CSR row 145087, above 867023. -/
theorem row_145087 : ordinaryPi (FullData.A.row (145087 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 867023) := ⟨Elkies28.K28Z021.datum260.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145087 : Fin 149155) 867023
    Elkies28.K28Z021.datum260.translatedRoot Elkies28.K28Z021.datum261.translatedRoot Elkies28.K28Z021.datum262.translatedRoot
    Elkies28.K28Z021.datum260.exponent Elkies28.K28Z021.datum261.exponent Elkies28.K28Z021.datum262.exponent
    Elkies28.K28Z021.datum260.root Elkies28.K28Z021.datum261.root Elkies28.K28Z021.datum262.root
    68677 68678 68679
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum260 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum260 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum260 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum261 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum261 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum261 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum262 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum262 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum262 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68679, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145087) =
      [(68677, 2), (68678, 2), (68679, 2)])

/-- Fully split scalar CSR row 145088, above 867067. -/
theorem row_145088 : ordinaryPi (FullData.A.row (145088 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 867067) := ⟨Elkies28.K28Z021.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145088 : Fin 149155) 867067
    Elkies28.K28Z021.datum264.translatedRoot Elkies28.K28Z021.datum265.translatedRoot Elkies28.K28Z021.datum266.translatedRoot
    Elkies28.K28Z021.datum264.exponent Elkies28.K28Z021.datum265.exponent Elkies28.K28Z021.datum266.exponent
    Elkies28.K28Z021.datum264.root Elkies28.K28Z021.datum265.root Elkies28.K28Z021.datum266.root
    68681 68682 68683
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum264 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum264 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum264 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum265 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum265 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum265 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68682, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum266 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum266 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum266 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68683, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145088) =
      [(68681, 2), (68682, 2), (68683, 2)])

/-- Fully split scalar CSR row 145089, above 867079. -/
theorem row_145089 : ordinaryPi (FullData.A.row (145089 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 867079) := ⟨Elkies28.K28Z021.datum267.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145089 : Fin 149155) 867079
    Elkies28.K28Z021.datum267.translatedRoot Elkies28.K28Z021.datum268.translatedRoot Elkies28.K28Z021.datum269.translatedRoot
    Elkies28.K28Z021.datum267.exponent Elkies28.K28Z021.datum268.exponent Elkies28.K28Z021.datum269.exponent
    Elkies28.K28Z021.datum267.root Elkies28.K28Z021.datum268.root Elkies28.K28Z021.datum269.root
    68684 68685 68686
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum267 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum267 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum267 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum268 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum268 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum268 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum269 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum269 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum269 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68686, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145089) =
      [(68684, 2), (68685, 2), (68686, 2)])

/-- Fully split scalar CSR row 145090, above 867121. -/
theorem row_145090 : ordinaryPi (FullData.A.row (145090 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 867121) := ⟨Elkies28.K28Z021.datum271.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145090 : Fin 149155) 867121
    Elkies28.K28Z021.datum271.translatedRoot Elkies28.K28Z021.datum272.translatedRoot Elkies28.K28Z021.datum273.translatedRoot
    Elkies28.K28Z021.datum271.exponent Elkies28.K28Z021.datum272.exponent Elkies28.K28Z021.datum273.exponent
    Elkies28.K28Z021.datum271.root Elkies28.K28Z021.datum272.root Elkies28.K28Z021.datum273.root
    68688 68689 68690
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum271 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum271 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum271 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum272 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum272 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum272 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum273 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum273 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum273 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68690, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145090) =
      [(68688, 2), (68689, 2), (68690, 2)])

/-- Fully split scalar CSR row 145091, above 867337. -/
theorem row_145091 : ordinaryPi (FullData.A.row (145091 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 867337) := ⟨Elkies28.K28Z021.datum285.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145091 : Fin 149155) 867337
    Elkies28.K28Z021.datum285.translatedRoot Elkies28.K28Z021.datum286.translatedRoot Elkies28.K28Z021.datum287.translatedRoot
    Elkies28.K28Z021.datum285.exponent Elkies28.K28Z021.datum286.exponent Elkies28.K28Z021.datum287.exponent
    Elkies28.K28Z021.datum285.root Elkies28.K28Z021.datum286.root Elkies28.K28Z021.datum287.root
    68702 68703 68704
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum285 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum285 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum285 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68702, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum286 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum286 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum286 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68703, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum287 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum287 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum287 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68704, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145091) =
      [(68702, 2), (68703, 2), (68704, 2)])

/-- Fully split scalar CSR row 145092, above 867371. -/
theorem row_145092 : ordinaryPi (FullData.A.row (145092 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 867371) := ⟨Elkies28.K28Z021.datum289.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145092 : Fin 149155) 867371
    Elkies28.K28Z021.datum289.translatedRoot Elkies28.K28Z021.datum290.translatedRoot Elkies28.K28Z021.datum291.translatedRoot
    Elkies28.K28Z021.datum289.exponent Elkies28.K28Z021.datum290.exponent Elkies28.K28Z021.datum291.exponent
    Elkies28.K28Z021.datum289.root Elkies28.K28Z021.datum290.root Elkies28.K28Z021.datum291.root
    68706 68707 68708
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum289 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum289 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum289 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum290 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum290 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum290 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum291 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum291 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum291 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68708, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145092) =
      [(68706, 2), (68707, 2), (68708, 2)])

/-- Fully split scalar CSR row 145093, above 867401. -/
theorem row_145093 : ordinaryPi (FullData.A.row (145093 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 867401) := ⟨Elkies28.K28Z021.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145093 : Fin 149155) 867401
    Elkies28.K28Z021.datum293.translatedRoot Elkies28.K28Z021.datum294.translatedRoot Elkies28.K28Z021.datum295.translatedRoot
    Elkies28.K28Z021.datum293.exponent Elkies28.K28Z021.datum294.exponent Elkies28.K28Z021.datum295.exponent
    Elkies28.K28Z021.datum293.root Elkies28.K28Z021.datum294.root Elkies28.K28Z021.datum295.root
    68710 68711 68712
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum293 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum293 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum293 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum294 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum294 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum294 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum295 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum295 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum295 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68712, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145093) =
      [(68710, 2), (68711, 2), (68712, 2)])

/-- Fully split scalar CSR row 145094, above 867413. -/
theorem row_145094 : ordinaryPi (FullData.A.row (145094 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 867413) := ⟨Elkies28.K28Z021.datum297.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145094 : Fin 149155) 867413
    Elkies28.K28Z021.datum297.translatedRoot Elkies28.K28Z021.datum298.translatedRoot Elkies28.K28Z021.datum299.translatedRoot
    Elkies28.K28Z021.datum297.exponent Elkies28.K28Z021.datum298.exponent Elkies28.K28Z021.datum299.exponent
    Elkies28.K28Z021.datum297.root Elkies28.K28Z021.datum298.root Elkies28.K28Z021.datum299.root
    68714 68715 68716
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum297 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum297 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum297 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68714, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum298 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum298 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum298 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum299 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum299 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum299 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68716, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145094) =
      [(68714, 2), (68715, 2), (68716, 2)])

/-- Fully split scalar CSR row 145095, above 867443. -/
theorem row_145095 : ordinaryPi (FullData.A.row (145095 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 867443) := ⟨Elkies28.K28Z021.datum300.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145095 : Fin 149155) 867443
    Elkies28.K28Z021.datum300.translatedRoot Elkies28.K28Z021.datum301.translatedRoot Elkies28.K28Z021.datum302.translatedRoot
    Elkies28.K28Z021.datum300.exponent Elkies28.K28Z021.datum301.exponent Elkies28.K28Z021.datum302.exponent
    Elkies28.K28Z021.datum300.root Elkies28.K28Z021.datum301.root Elkies28.K28Z021.datum302.root
    68717 68718 68719
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum300 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum300 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum300 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum301 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum301 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum301 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum302 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum302 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum302 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68719, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145095) =
      [(68717, 2), (68718, 2), (68719, 2)])

/-- Fully split scalar CSR row 145096, above 867509. -/
theorem row_145096 : ordinaryPi (FullData.A.row (145096 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 867509) := ⟨Elkies28.K28Z021.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145096 : Fin 149155) 867509
    Elkies28.K28Z021.datum307.translatedRoot Elkies28.K28Z021.datum308.translatedRoot Elkies28.K28Z021.datum309.translatedRoot
    Elkies28.K28Z021.datum307.exponent Elkies28.K28Z021.datum308.exponent Elkies28.K28Z021.datum309.exponent
    Elkies28.K28Z021.datum307.root Elkies28.K28Z021.datum308.root Elkies28.K28Z021.datum309.root
    68724 68725 68726
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum307 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum307 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum307 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum308 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum308 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum308 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum309 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum309 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum309 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68726, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145096) =
      [(68724, 2), (68725, 2), (68726, 2)])

/-- Fully split scalar CSR row 145097, above 867641. -/
theorem row_145097 : ordinaryPi (FullData.A.row (145097 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 867641) := ⟨Elkies28.K28Z021.datum320.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145097 : Fin 149155) 867641
    Elkies28.K28Z021.datum320.translatedRoot Elkies28.K28Z021.datum321.translatedRoot Elkies28.K28Z021.datum322.translatedRoot
    Elkies28.K28Z021.datum320.exponent Elkies28.K28Z021.datum321.exponent Elkies28.K28Z021.datum322.exponent
    Elkies28.K28Z021.datum320.root Elkies28.K28Z021.datum321.root Elkies28.K28Z021.datum322.root
    68737 68738 68739
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum320 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum320 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum320 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum321 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum321 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum321 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum322 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum322 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum322 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68739, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145097) =
      [(68737, 2), (68738, 2), (68739, 2)])

/-- Fully split scalar CSR row 145098, above 867743. -/
theorem row_145098 : ordinaryPi (FullData.A.row (145098 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 867743) := ⟨Elkies28.K28Z021.datum329.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145098 : Fin 149155) 867743
    Elkies28.K28Z021.datum329.translatedRoot Elkies28.K28Z021.datum330.translatedRoot Elkies28.K28Z021.datum331.translatedRoot
    Elkies28.K28Z021.datum329.exponent Elkies28.K28Z021.datum330.exponent Elkies28.K28Z021.datum331.exponent
    Elkies28.K28Z021.datum329.root Elkies28.K28Z021.datum330.root Elkies28.K28Z021.datum331.root
    68746 68747 68748
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum329 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum329 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum329 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum330 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum330 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum330 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum331 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum331 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum331 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68748, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145098) =
      [(68746, 2), (68747, 2), (68748, 2)])

/-- Fully split scalar CSR row 145099, above 867803. -/
theorem row_145099 : ordinaryPi (FullData.A.row (145099 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 867803) := ⟨Elkies28.K28Z021.datum333.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145099 : Fin 149155) 867803
    Elkies28.K28Z021.datum333.translatedRoot Elkies28.K28Z021.datum334.translatedRoot Elkies28.K28Z021.datum335.translatedRoot
    Elkies28.K28Z021.datum333.exponent Elkies28.K28Z021.datum334.exponent Elkies28.K28Z021.datum335.exponent
    Elkies28.K28Z021.datum333.root Elkies28.K28Z021.datum334.root Elkies28.K28Z021.datum335.root
    68750 68751 68752
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum333 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum333 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum333 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68750, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum334 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum334 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum334 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum335 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum335 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum335 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68752, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145099) =
      [(68750, 2), (68751, 2), (68752, 2)])

/-- Fully split scalar CSR row 145100, above 867913. -/
theorem row_145100 : ordinaryPi (FullData.A.row (145100 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 867913) := ⟨Elkies28.K28Z021.datum342.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145100 : Fin 149155) 867913
    Elkies28.K28Z021.datum342.translatedRoot Elkies28.K28Z021.datum343.translatedRoot Elkies28.K28Z021.datum344.translatedRoot
    Elkies28.K28Z021.datum342.exponent Elkies28.K28Z021.datum343.exponent Elkies28.K28Z021.datum344.exponent
    Elkies28.K28Z021.datum342.root Elkies28.K28Z021.datum343.root Elkies28.K28Z021.datum344.root
    68759 68760 68761
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum342 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum342 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum342 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68759, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum343 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum343 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum343 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum344 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum344 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum344 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68761, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145100) =
      [(68759, 2), (68760, 2), (68761, 2)])

/-- Fully split scalar CSR row 145101, above 868151. -/
theorem row_145101 : ordinaryPi (FullData.A.row (145101 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 868151) := ⟨Elkies28.K28Z021.datum354.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145101 : Fin 149155) 868151
    Elkies28.K28Z021.datum354.translatedRoot Elkies28.K28Z021.datum355.translatedRoot Elkies28.K28Z021.datum356.translatedRoot
    Elkies28.K28Z021.datum354.exponent Elkies28.K28Z021.datum355.exponent Elkies28.K28Z021.datum356.exponent
    Elkies28.K28Z021.datum354.root Elkies28.K28Z021.datum355.root Elkies28.K28Z021.datum356.root
    68771 68772 68773
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum354 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum354 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum354 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68771, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum355 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum355 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum355 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum356 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum356 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum356 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68773, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145101) =
      [(68771, 2), (68772, 2), (68773, 2)])

/-- Fully split scalar CSR row 145102, above 868171. -/
theorem row_145102 : ordinaryPi (FullData.A.row (145102 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 868171) := ⟨Elkies28.K28Z021.datum357.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145102 : Fin 149155) 868171
    Elkies28.K28Z021.datum357.translatedRoot Elkies28.K28Z021.datum358.translatedRoot Elkies28.K28Z021.datum359.translatedRoot
    Elkies28.K28Z021.datum357.exponent Elkies28.K28Z021.datum358.exponent Elkies28.K28Z021.datum359.exponent
    Elkies28.K28Z021.datum357.root Elkies28.K28Z021.datum358.root Elkies28.K28Z021.datum359.root
    68774 68775 68776
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum357 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum357 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum357 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum358 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum358 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum358 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68775, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum359 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum359 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum359 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68776, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145102) =
      [(68774, 2), (68775, 2), (68776, 2)])

/-- Fully split scalar CSR row 145103, above 868211. -/
theorem row_145103 : ordinaryPi (FullData.A.row (145103 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 868211) := ⟨Elkies28.K28Z021.datum361.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145103 : Fin 149155) 868211
    Elkies28.K28Z021.datum361.translatedRoot Elkies28.K28Z021.datum362.translatedRoot Elkies28.K28Z021.datum363.translatedRoot
    Elkies28.K28Z021.datum361.exponent Elkies28.K28Z021.datum362.exponent Elkies28.K28Z021.datum363.exponent
    Elkies28.K28Z021.datum361.root Elkies28.K28Z021.datum362.root Elkies28.K28Z021.datum363.root
    68778 68779 68780
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum361 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum361 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum361 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum362 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum362 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum362 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum363 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum363 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum363 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68780, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145103) =
      [(68778, 2), (68779, 2), (68780, 2)])

/-- Fully split scalar CSR row 145104, above 868489. -/
theorem row_145104 : ordinaryPi (FullData.A.row (145104 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 868489) := ⟨Elkies28.K28Z021.datum373.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145104 : Fin 149155) 868489
    Elkies28.K28Z021.datum373.translatedRoot Elkies28.K28Z021.datum374.translatedRoot Elkies28.K28Z021.datum375.translatedRoot
    Elkies28.K28Z021.datum373.exponent Elkies28.K28Z021.datum374.exponent Elkies28.K28Z021.datum375.exponent
    Elkies28.K28Z021.datum373.root Elkies28.K28Z021.datum374.root Elkies28.K28Z021.datum375.root
    68790 68791 68792
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum373 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum373 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum373 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum374 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum374 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum374 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum375 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum375 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum375 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68792, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145104) =
      [(68790, 2), (68791, 2), (68792, 2)])

/-- Fully split scalar CSR row 145105, above 868493. -/
theorem row_145105 : ordinaryPi (FullData.A.row (145105 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 868493) := ⟨Elkies28.K28Z021.datum376.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145105 : Fin 149155) 868493
    Elkies28.K28Z021.datum376.translatedRoot Elkies28.K28Z021.datum377.translatedRoot Elkies28.K28Z021.datum378.translatedRoot
    Elkies28.K28Z021.datum376.exponent Elkies28.K28Z021.datum377.exponent Elkies28.K28Z021.datum378.exponent
    Elkies28.K28Z021.datum376.root Elkies28.K28Z021.datum377.root Elkies28.K28Z021.datum378.root
    68793 68794 68795
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum376 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum376 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum376 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum377 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum377 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum377 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum378 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum378 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum378 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68795, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145105) =
      [(68793, 2), (68794, 2), (68795, 2)])

/-- Fully split scalar CSR row 145106, above 868559. -/
theorem row_145106 : ordinaryPi (FullData.A.row (145106 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 868559) := ⟨Elkies28.K28Z021.datum381.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145106 : Fin 149155) 868559
    Elkies28.K28Z021.datum381.translatedRoot Elkies28.K28Z021.datum382.translatedRoot Elkies28.K28Z021.datum383.translatedRoot
    Elkies28.K28Z021.datum381.exponent Elkies28.K28Z021.datum382.exponent Elkies28.K28Z021.datum383.exponent
    Elkies28.K28Z021.datum381.root Elkies28.K28Z021.datum382.root Elkies28.K28Z021.datum383.root
    68798 68799 68800
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum381 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum381 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum381 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum382 ∈ Elkies28.K28C343.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum382 ∈ Elkies28.K28T00N042.rawData := by
        rw [Elkies28.K28T00N042.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum382 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum383 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum383 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum383 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68800, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145106) =
      [(68798, 2), (68799, 2), (68800, 2)])

/-- Fully split scalar CSR row 145107, above 868561. -/
theorem row_145107 : ordinaryPi (FullData.A.row (145107 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 868561) := ⟨Elkies28.K28Z021.datum384.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145107 : Fin 149155) 868561
    Elkies28.K28Z021.datum384.translatedRoot Elkies28.K28Z021.datum385.translatedRoot Elkies28.K28Z021.datum386.translatedRoot
    Elkies28.K28Z021.datum384.exponent Elkies28.K28Z021.datum385.exponent Elkies28.K28Z021.datum386.exponent
    Elkies28.K28Z021.datum384.root Elkies28.K28Z021.datum385.root Elkies28.K28Z021.datum386.root
    68801 68802 68803
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum384 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum384 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum384 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum385 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum385 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum385 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum386 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum386 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum386 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68803, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145107) =
      [(68801, 2), (68802, 2), (68803, 2)])

/-- Fully split scalar CSR row 145108, above 868603. -/
theorem row_145108 : ordinaryPi (FullData.A.row (145108 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 868603) := ⟨Elkies28.K28Z021.datum388.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145108 : Fin 149155) 868603
    Elkies28.K28Z021.datum388.translatedRoot Elkies28.K28Z021.datum389.translatedRoot Elkies28.K28Z021.datum390.translatedRoot
    Elkies28.K28Z021.datum388.exponent Elkies28.K28Z021.datum389.exponent Elkies28.K28Z021.datum390.exponent
    Elkies28.K28Z021.datum388.root Elkies28.K28Z021.datum389.root Elkies28.K28Z021.datum390.root
    68805 68806 68807
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum388 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum388 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum388 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum389 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum389 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum389 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum390 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum390 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum390 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68807, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145108) =
      [(68805, 2), (68806, 2), (68807, 2)])

/-- Fully split scalar CSR row 145109, above 868771. -/
theorem row_145109 : ordinaryPi (FullData.A.row (145109 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 868771) := ⟨Elkies28.K28Z021.datum396.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145109 : Fin 149155) 868771
    Elkies28.K28Z021.datum396.translatedRoot Elkies28.K28Z021.datum397.translatedRoot Elkies28.K28Z021.datum398.translatedRoot
    Elkies28.K28Z021.datum396.exponent Elkies28.K28Z021.datum397.exponent Elkies28.K28Z021.datum398.exponent
    Elkies28.K28Z021.datum396.root Elkies28.K28Z021.datum397.root Elkies28.K28Z021.datum398.root
    68813 68814 68815
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum396 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum396 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum396 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68813, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum397 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum397 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum397 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum398 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum398 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum398 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68815, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145109) =
      [(68813, 2), (68814, 2), (68815, 2)])

/-- Fully split scalar CSR row 145110, above 868873. -/
theorem row_145110 : ordinaryPi (FullData.A.row (145110 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 868873) := ⟨Elkies28.K28Z021.datum404.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145110 : Fin 149155) 868873
    Elkies28.K28Z021.datum404.translatedRoot Elkies28.K28Z021.datum405.translatedRoot Elkies28.K28Z021.datum406.translatedRoot
    Elkies28.K28Z021.datum404.exponent Elkies28.K28Z021.datum405.exponent Elkies28.K28Z021.datum406.exponent
    Elkies28.K28Z021.datum404.root Elkies28.K28Z021.datum405.root Elkies28.K28Z021.datum406.root
    68821 68822 68823
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum404 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum404 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum404 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum404 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum404 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum405 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum405 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum405 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum405 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum405 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum406 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum406 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum406 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum406 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum406 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68823, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145110) =
      [(68821, 2), (68822, 2), (68823, 2)])

/-- Fully split scalar CSR row 145111, above 869039. -/
theorem row_145111 : ordinaryPi (FullData.A.row (145111 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 869039) := ⟨Elkies28.K28Z021.datum415.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145111 : Fin 149155) 869039
    Elkies28.K28Z021.datum415.translatedRoot Elkies28.K28Z021.datum416.translatedRoot Elkies28.K28Z021.datum417.translatedRoot
    Elkies28.K28Z021.datum415.exponent Elkies28.K28Z021.datum416.exponent Elkies28.K28Z021.datum417.exponent
    Elkies28.K28Z021.datum415.root Elkies28.K28Z021.datum416.root Elkies28.K28Z021.datum417.root
    68832 68833 68834
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum415 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum415 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum415 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum415 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum415 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum416 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum416 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum416 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum416 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum416 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum417 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum417 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum417 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68834, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145111) =
      [(68832, 2), (68833, 2), (68834, 2)])

/-- Fully split scalar CSR row 145112, above 869053. -/
theorem row_145112 : ordinaryPi (FullData.A.row (145112 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 869053) := ⟨Elkies28.K28Z021.datum418.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145112 : Fin 149155) 869053
    Elkies28.K28Z021.datum418.translatedRoot Elkies28.K28Z021.datum419.translatedRoot Elkies28.K28Z021.datum420.translatedRoot
    Elkies28.K28Z021.datum418.exponent Elkies28.K28Z021.datum419.exponent Elkies28.K28Z021.datum420.exponent
    Elkies28.K28Z021.datum418.root Elkies28.K28Z021.datum419.root Elkies28.K28Z021.datum420.root
    68835 68836 68837
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum418 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum418 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum418 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum419 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum419 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum419 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum419 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum419 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum420 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum420 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum420 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum420 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum420 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68837, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145112) =
      [(68835, 2), (68836, 2), (68837, 2)])

/-- Fully split scalar CSR row 145113, above 869173. -/
theorem row_145113 : ordinaryPi (FullData.A.row (145113 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 869173) := ⟨Elkies28.K28Z021.datum422.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145113 : Fin 149155) 869173
    Elkies28.K28Z021.datum422.translatedRoot Elkies28.K28Z021.datum423.translatedRoot Elkies28.K28Z021.datum424.translatedRoot
    Elkies28.K28Z021.datum422.exponent Elkies28.K28Z021.datum423.exponent Elkies28.K28Z021.datum424.exponent
    Elkies28.K28Z021.datum422.root Elkies28.K28Z021.datum423.root Elkies28.K28Z021.datum424.root
    68839 68840 68841
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum422 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum422 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum422 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum422 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum422 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum423 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum423 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum423 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum423 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum423 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum424 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum424 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum424 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum424 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum424 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68841, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145113) =
      [(68839, 2), (68840, 2), (68841, 2)])

/-- Fully split scalar CSR row 145114, above 869233. -/
theorem row_145114 : ordinaryPi (FullData.A.row (145114 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 869233) := ⟨Elkies28.K28Z021.datum426.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145114 : Fin 149155) 869233
    Elkies28.K28Z021.datum426.translatedRoot Elkies28.K28Z021.datum427.translatedRoot Elkies28.K28Z021.datum428.translatedRoot
    Elkies28.K28Z021.datum426.exponent Elkies28.K28Z021.datum427.exponent Elkies28.K28Z021.datum428.exponent
    Elkies28.K28Z021.datum426.root Elkies28.K28Z021.datum427.root Elkies28.K28Z021.datum428.root
    68843 68844 68845
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum426 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum426 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum426 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum426 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum426 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum427 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum427 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum427 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum427 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum427 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum428 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum428 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum428 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum428 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum428 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68845, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145114) =
      [(68843, 2), (68844, 2), (68845, 2)])

/-- Fully split scalar CSR row 145115, above 869293. -/
theorem row_145115 : ordinaryPi (FullData.A.row (145115 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 869293) := ⟨Elkies28.K28Z021.datum434.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145115 : Fin 149155) 869293
    Elkies28.K28Z021.datum434.translatedRoot Elkies28.K28Z021.datum435.translatedRoot Elkies28.K28Z021.datum436.translatedRoot
    Elkies28.K28Z021.datum434.exponent Elkies28.K28Z021.datum435.exponent Elkies28.K28Z021.datum436.exponent
    Elkies28.K28Z021.datum434.root Elkies28.K28Z021.datum435.root Elkies28.K28Z021.datum436.root
    68851 68852 68853
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum434 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum434 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum434 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum434 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum434 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum435 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum435 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum435 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum435 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum435 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum436 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum436 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum436 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum436 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum436 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68853, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145115) =
      [(68851, 2), (68852, 2), (68853, 2)])

/-- Fully split scalar CSR row 145116, above 869317. -/
theorem row_145116 : ordinaryPi (FullData.A.row (145116 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 869317) := ⟨Elkies28.K28Z021.datum438.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145116 : Fin 149155) 869317
    Elkies28.K28Z021.datum438.translatedRoot Elkies28.K28Z021.datum439.translatedRoot Elkies28.K28Z021.datum440.translatedRoot
    Elkies28.K28Z021.datum438.exponent Elkies28.K28Z021.datum439.exponent Elkies28.K28Z021.datum440.exponent
    Elkies28.K28Z021.datum438.root Elkies28.K28Z021.datum439.root Elkies28.K28Z021.datum440.root
    68855 68856 68857
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum438 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum438 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum438 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum438 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum438 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68855, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum439 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum439 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum439 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum439 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum439 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68856, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum440 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum440 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum440 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum440 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum440 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68857, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145116) =
      [(68855, 2), (68856, 2), (68857, 2)])

/-- Fully split scalar CSR row 145117, above 869501. -/
theorem row_145117 : ordinaryPi (FullData.A.row (145117 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 869501) := ⟨Elkies28.K28Z021.datum450.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145117 : Fin 149155) 869501
    Elkies28.K28Z021.datum450.translatedRoot Elkies28.K28Z021.datum451.translatedRoot Elkies28.K28Z021.datum452.translatedRoot
    Elkies28.K28Z021.datum450.exponent Elkies28.K28Z021.datum451.exponent Elkies28.K28Z021.datum452.exponent
    Elkies28.K28Z021.datum450.root Elkies28.K28Z021.datum451.root Elkies28.K28Z021.datum452.root
    68867 68868 68869
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum450 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum450 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum450 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum450 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum450 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum451 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum451 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum451 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum451 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum451 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum452 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum452 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum452 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum452 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum452 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68869, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145117) =
      [(68867, 2), (68868, 2), (68869, 2)])

/-- Fully split scalar CSR row 145118, above 869563. -/
theorem row_145118 : ordinaryPi (FullData.A.row (145118 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 869563) := ⟨Elkies28.K28Z021.datum455.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145118 : Fin 149155) 869563
    Elkies28.K28Z021.datum455.translatedRoot Elkies28.K28Z021.datum456.translatedRoot Elkies28.K28Z021.datum457.translatedRoot
    Elkies28.K28Z021.datum455.exponent Elkies28.K28Z021.datum456.exponent Elkies28.K28Z021.datum457.exponent
    Elkies28.K28Z021.datum455.root Elkies28.K28Z021.datum456.root Elkies28.K28Z021.datum457.root
    68872 68873 68874
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum455 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum455 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum455 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum455 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum455 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum456 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum456 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum456 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum456 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum456 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum457 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum457 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum457 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum457 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum457 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68874, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145118) =
      [(68872, 2), (68873, 2), (68874, 2)])

/-- Fully split scalar CSR row 145119, above 869707. -/
theorem row_145119 : ordinaryPi (FullData.A.row (145119 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 869707) := ⟨Elkies28.K28Z021.datum463.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145119 : Fin 149155) 869707
    Elkies28.K28Z021.datum463.translatedRoot Elkies28.K28Z021.datum464.translatedRoot Elkies28.K28Z021.datum465.translatedRoot
    Elkies28.K28Z021.datum463.exponent Elkies28.K28Z021.datum464.exponent Elkies28.K28Z021.datum465.exponent
    Elkies28.K28Z021.datum463.root Elkies28.K28Z021.datum464.root Elkies28.K28Z021.datum465.root
    68880 68881 68882
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum463 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum463 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum463 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum464 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum464 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum464 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum464 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum464 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum465 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum465 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum465 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum465 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum465 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68882, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145119) =
      [(68880, 2), (68881, 2), (68882, 2)])

/-- Fully split scalar CSR row 145120, above 869717. -/
theorem row_145120 : ordinaryPi (FullData.A.row (145120 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 869717) := ⟨Elkies28.K28Z021.datum466.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145120 : Fin 149155) 869717
    Elkies28.K28Z021.datum466.translatedRoot Elkies28.K28Z021.datum467.translatedRoot Elkies28.K28Z021.datum468.translatedRoot
    Elkies28.K28Z021.datum466.exponent Elkies28.K28Z021.datum467.exponent Elkies28.K28Z021.datum468.exponent
    Elkies28.K28Z021.datum466.root Elkies28.K28Z021.datum467.root Elkies28.K28Z021.datum468.root
    68883 68884 68885
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum466 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum466 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum466 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum466 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum466 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68883, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum467 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum467 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum467 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum467 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum467 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum468 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum468 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum468 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum468 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum468 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68885, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145120) =
      [(68883, 2), (68884, 2), (68885, 2)])

/-- Fully split scalar CSR row 145121, above 869773. -/
theorem row_145121 : ordinaryPi (FullData.A.row (145121 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 869773) := ⟨Elkies28.K28Z021.datum470.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145121 : Fin 149155) 869773
    Elkies28.K28Z021.datum470.translatedRoot Elkies28.K28Z021.datum471.translatedRoot Elkies28.K28Z021.datum472.translatedRoot
    Elkies28.K28Z021.datum470.exponent Elkies28.K28Z021.datum471.exponent Elkies28.K28Z021.datum472.exponent
    Elkies28.K28Z021.datum470.root Elkies28.K28Z021.datum471.root Elkies28.K28Z021.datum472.root
    68887 68888 68889
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum470 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum470 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum470 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum470 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum470 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum471 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum471 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum471 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum471 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum471 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum472 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum472 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum472 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68889, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145121) =
      [(68887, 2), (68888, 2), (68889, 2)])

/-- Fully split scalar CSR row 145122, above 869779. -/
theorem row_145122 : ordinaryPi (FullData.A.row (145122 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 869779) := ⟨Elkies28.K28Z021.datum474.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145122 : Fin 149155) 869779
    Elkies28.K28Z021.datum474.translatedRoot Elkies28.K28Z021.datum475.translatedRoot Elkies28.K28Z021.datum476.translatedRoot
    Elkies28.K28Z021.datum474.exponent Elkies28.K28Z021.datum475.exponent Elkies28.K28Z021.datum476.exponent
    Elkies28.K28Z021.datum474.root Elkies28.K28Z021.datum475.root Elkies28.K28Z021.datum476.root
    68891 68892 68893
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum474 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum474 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum474 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum475 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum475 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum475 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum475 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum475 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum476 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum476 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum476 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum476 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum476 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68893, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145122) =
      [(68891, 2), (68892, 2), (68893, 2)])

/-- Fully split scalar CSR row 145123, above 869807. -/
theorem row_145123 : ordinaryPi (FullData.A.row (145123 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 869807) := ⟨Elkies28.K28Z021.datum477.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145123 : Fin 149155) 869807
    Elkies28.K28Z021.datum477.translatedRoot Elkies28.K28Z021.datum478.translatedRoot Elkies28.K28Z021.datum479.translatedRoot
    Elkies28.K28Z021.datum477.exponent Elkies28.K28Z021.datum478.exponent Elkies28.K28Z021.datum479.exponent
    Elkies28.K28Z021.datum477.root Elkies28.K28Z021.datum478.root Elkies28.K28Z021.datum479.root
    68894 68895 68896
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum477 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum477 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum477 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum477 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum477 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum478 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum478 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum478 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum479 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum479 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum479 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68896, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145123) =
      [(68894, 2), (68895, 2), (68896, 2)])

/-- Fully split scalar CSR row 145124, above 869849. -/
theorem row_145124 : ordinaryPi (FullData.A.row (145124 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 869849) := ⟨Elkies28.K28Z021.datum481.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145124 : Fin 149155) 869849
    Elkies28.K28Z021.datum481.translatedRoot Elkies28.K28Z021.datum482.translatedRoot Elkies28.K28Z021.datum483.translatedRoot
    Elkies28.K28Z021.datum481.exponent Elkies28.K28Z021.datum482.exponent Elkies28.K28Z021.datum483.exponent
    Elkies28.K28Z021.datum481.root Elkies28.K28Z021.datum482.root Elkies28.K28Z021.datum483.root
    68898 68899 68900
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum481 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum481 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum481 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum481 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum481 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68898, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum482 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum482 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum482 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum482 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum482 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum483 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum483 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum483 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum483 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum483 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68900, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145124) =
      [(68898, 2), (68899, 2), (68900, 2)])

/-- Fully split scalar CSR row 145125, above 869887. -/
theorem row_145125 : ordinaryPi (FullData.A.row (145125 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 869887) := ⟨Elkies28.K28Z021.datum486.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145125 : Fin 149155) 869887
    Elkies28.K28Z021.datum486.translatedRoot Elkies28.K28Z021.datum487.translatedRoot Elkies28.K28Z021.datum488.translatedRoot
    Elkies28.K28Z021.datum486.exponent Elkies28.K28Z021.datum487.exponent Elkies28.K28Z021.datum488.exponent
    Elkies28.K28Z021.datum486.root Elkies28.K28Z021.datum487.root Elkies28.K28Z021.datum488.root
    68903 68904 68905
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum486 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum486 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum486 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum487 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum487 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum487 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum488 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum488 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum488 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68905, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145125) =
      [(68903, 2), (68904, 2), (68905, 2)])

/-- Fully split scalar CSR row 145126, above 869893. -/
theorem row_145126 : ordinaryPi (FullData.A.row (145126 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 869893) := ⟨Elkies28.K28Z021.datum489.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145126 : Fin 149155) 869893
    Elkies28.K28Z021.datum489.translatedRoot Elkies28.K28Z021.datum490.translatedRoot Elkies28.K28Z021.datum491.translatedRoot
    Elkies28.K28Z021.datum489.exponent Elkies28.K28Z021.datum490.exponent Elkies28.K28Z021.datum491.exponent
    Elkies28.K28Z021.datum489.root Elkies28.K28Z021.datum490.root Elkies28.K28Z021.datum491.root
    68906 68907 68908
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum489 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum489 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum489 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum489 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum489 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68906, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum490 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum490 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum490 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum490 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum490 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68907, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum491 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum491 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum491 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum491 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum491 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68908, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145126) =
      [(68906, 2), (68907, 2), (68908, 2)])

/-- Fully split scalar CSR row 145127, above 870013. -/
theorem row_145127 : ordinaryPi (FullData.A.row (145127 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 870013) := ⟨Elkies28.K28Z021.datum496.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145127 : Fin 149155) 870013
    Elkies28.K28Z021.datum496.translatedRoot Elkies28.K28Z021.datum497.translatedRoot Elkies28.K28Z021.datum498.translatedRoot
    Elkies28.K28Z021.datum496.exponent Elkies28.K28Z021.datum497.exponent Elkies28.K28Z021.datum498.exponent
    Elkies28.K28Z021.datum496.root Elkies28.K28Z021.datum497.root Elkies28.K28Z021.datum498.root
    68913 68914 68915
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum496 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum496 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum496 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum496 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum496 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum497 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum497 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum497 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum497 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum497 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68914, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum498 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum498 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum498 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum498 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum498 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68915, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145127) =
      [(68913, 2), (68914, 2), (68915, 2)])

/-- Fully split scalar CSR row 145128, above 870047. -/
theorem row_145128 : ordinaryPi (FullData.A.row (145128 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 870047) := ⟨Elkies28.K28Z021.datum500.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145128 : Fin 149155) 870047
    Elkies28.K28Z021.datum500.translatedRoot Elkies28.K28Z021.datum501.translatedRoot Elkies28.K28Z021.datum502.translatedRoot
    Elkies28.K28Z021.datum500.exponent Elkies28.K28Z021.datum501.exponent Elkies28.K28Z021.datum502.exponent
    Elkies28.K28Z021.datum500.root Elkies28.K28Z021.datum501.root Elkies28.K28Z021.datum502.root
    68917 68918 68919
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum500 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum500 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum500 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum500 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum500 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum501 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum501 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum501 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum501 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum501 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum502 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum502 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum502 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum502 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum502 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68919, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145128) =
      [(68917, 2), (68918, 2), (68919, 2)])

/-- Fully split scalar CSR row 145129, above 870049. -/
theorem row_145129 : ordinaryPi (FullData.A.row (145129 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 870049) := ⟨Elkies28.K28Z021.datum503.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145129 : Fin 149155) 870049
    Elkies28.K28Z021.datum503.translatedRoot Elkies28.K28Z021.datum504.translatedRoot Elkies28.K28Z021.datum505.translatedRoot
    Elkies28.K28Z021.datum503.exponent Elkies28.K28Z021.datum504.exponent Elkies28.K28Z021.datum505.exponent
    Elkies28.K28Z021.datum503.root Elkies28.K28Z021.datum504.root Elkies28.K28Z021.datum505.root
    68920 68921 68922
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum503 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum503 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum503 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum503 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum503 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68920, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum504 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum504 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum504 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum504 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum504 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum505 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum505 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum505 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68922, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145129) =
      [(68920, 2), (68921, 2), (68922, 2)])

/-- Fully split scalar CSR row 145130, above 870109. -/
theorem row_145130 : ordinaryPi (FullData.A.row (145130 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 870109) := ⟨Elkies28.K28Z021.datum509.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145130 : Fin 149155) 870109
    Elkies28.K28Z021.datum509.translatedRoot Elkies28.K28Z021.datum510.translatedRoot Elkies28.K28Z021.datum511.translatedRoot
    Elkies28.K28Z021.datum509.exponent Elkies28.K28Z021.datum510.exponent Elkies28.K28Z021.datum511.exponent
    Elkies28.K28Z021.datum509.root Elkies28.K28Z021.datum510.root Elkies28.K28Z021.datum511.root
    68926 68927 68928
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum509 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum509 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum509 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum509 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum509 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68926, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum510 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum510 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum510 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum510 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum510 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum511 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum511 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum511 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum511 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum511 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68928, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145130) =
      [(68926, 2), (68927, 2), (68928, 2)])

/-- Fully split scalar CSR row 145131, above 870127. -/
theorem row_145131 : ordinaryPi (FullData.A.row (145131 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 870127) := ⟨Elkies28.K28Z021.datum512.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145131 : Fin 149155) 870127
    Elkies28.K28Z021.datum512.translatedRoot Elkies28.K28Z021.datum513.translatedRoot Elkies28.K28Z021.datum514.translatedRoot
    Elkies28.K28Z021.datum512.exponent Elkies28.K28Z021.datum513.exponent Elkies28.K28Z021.datum514.exponent
    Elkies28.K28Z021.datum512.root Elkies28.K28Z021.datum513.root Elkies28.K28Z021.datum514.root
    68929 68930 68931
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum512 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum512 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum512 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68929, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum513 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum513 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum513 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum513 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum513 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68930, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum514 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum514 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum514 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum514 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum514 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68931, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145131) =
      [(68929, 2), (68930, 2), (68931, 2)])

/-- Fully split scalar CSR row 145132, above 870151. -/
theorem row_145132 : ordinaryPi (FullData.A.row (145132 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 870151) := ⟨Elkies28.K28Z021.datum517.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145132 : Fin 149155) 870151
    Elkies28.K28Z021.datum517.translatedRoot Elkies28.K28Z021.datum518.translatedRoot Elkies28.K28Z021.datum519.translatedRoot
    Elkies28.K28Z021.datum517.exponent Elkies28.K28Z021.datum518.exponent Elkies28.K28Z021.datum519.exponent
    Elkies28.K28Z021.datum517.root Elkies28.K28Z021.datum518.root Elkies28.K28Z021.datum519.root
    68934 68935 68936
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum517 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum517 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum517 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum518 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum518 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum518 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum518 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum518 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum519 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum519 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum519 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum519 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum519 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68936, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145132) =
      [(68934, 2), (68935, 2), (68936, 2)])

/-- Fully split scalar CSR row 145133, above 870169. -/
theorem row_145133 : ordinaryPi (FullData.A.row (145133 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 870169) := ⟨Elkies28.K28Z021.datum521.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145133 : Fin 149155) 870169
    Elkies28.K28Z021.datum521.translatedRoot Elkies28.K28Z021.datum522.translatedRoot Elkies28.K28Z021.datum523.translatedRoot
    Elkies28.K28Z021.datum521.exponent Elkies28.K28Z021.datum522.exponent Elkies28.K28Z021.datum523.exponent
    Elkies28.K28Z021.datum521.root Elkies28.K28Z021.datum522.root Elkies28.K28Z021.datum523.root
    68938 68939 68940
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum521 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum521 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum521 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum521 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum521 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68938, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum522 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum522 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum522 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum522 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum522 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum523 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum523 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum523 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum523 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum523 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68940, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145133) =
      [(68938, 2), (68939, 2), (68940, 2)])

/-- Fully split scalar CSR row 145134, above 870241. -/
theorem row_145134 : ordinaryPi (FullData.A.row (145134 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 870241) := ⟨Elkies28.K28Z021.datum530.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145134 : Fin 149155) 870241
    Elkies28.K28Z021.datum530.translatedRoot Elkies28.K28Z021.datum531.translatedRoot Elkies28.K28Z021.datum532.translatedRoot
    Elkies28.K28Z021.datum530.exponent Elkies28.K28Z021.datum531.exponent Elkies28.K28Z021.datum532.exponent
    Elkies28.K28Z021.datum530.root Elkies28.K28Z021.datum531.root Elkies28.K28Z021.datum532.root
    68947 68948 68949
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum530 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum530 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum530 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum530 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum530 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum531 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum531 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum531 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum531 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum531 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum532 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum532 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum532 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum532 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum532 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68949, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145134) =
      [(68947, 2), (68948, 2), (68949, 2)])

/-- Fully split scalar CSR row 145135, above 870391. -/
theorem row_145135 : ordinaryPi (FullData.A.row (145135 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 870391) := ⟨Elkies28.K28Z021.datum534.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145135 : Fin 149155) 870391
    Elkies28.K28Z021.datum534.translatedRoot Elkies28.K28Z021.datum535.translatedRoot Elkies28.K28Z021.datum536.translatedRoot
    Elkies28.K28Z021.datum534.exponent Elkies28.K28Z021.datum535.exponent Elkies28.K28Z021.datum536.exponent
    Elkies28.K28Z021.datum534.root Elkies28.K28Z021.datum535.root Elkies28.K28Z021.datum536.root
    68951 68952 68953
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum534 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum534 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum534 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum534 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum534 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum535 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum535 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum535 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum535 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum535 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum536 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum536 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum536 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68953, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145135) =
      [(68951, 2), (68952, 2), (68953, 2)])

/-- Fully split scalar CSR row 145136, above 870517. -/
theorem row_145136 : ordinaryPi (FullData.A.row (145136 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 870517) := ⟨Elkies28.K28Z021.datum545.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145136 : Fin 149155) 870517
    Elkies28.K28Z021.datum545.translatedRoot Elkies28.K28Z021.datum546.translatedRoot Elkies28.K28Z021.datum547.translatedRoot
    Elkies28.K28Z021.datum545.exponent Elkies28.K28Z021.datum546.exponent Elkies28.K28Z021.datum547.exponent
    Elkies28.K28Z021.datum545.root Elkies28.K28Z021.datum546.root Elkies28.K28Z021.datum547.root
    68962 68963 68964
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum545 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum545 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum545 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum545 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum545 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum546 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum546 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum546 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum546 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum546 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum547 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum547 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum547 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum547 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum547 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68964, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145136) =
      [(68962, 2), (68963, 2), (68964, 2)])

/-- Fully split scalar CSR row 145137, above 870533. -/
theorem row_145137 : ordinaryPi (FullData.A.row (145137 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 870533) := ⟨Elkies28.K28Z021.datum548.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145137 : Fin 149155) 870533
    Elkies28.K28Z021.datum548.translatedRoot Elkies28.K28Z021.datum549.translatedRoot Elkies28.K28Z021.datum550.translatedRoot
    Elkies28.K28Z021.datum548.exponent Elkies28.K28Z021.datum549.exponent Elkies28.K28Z021.datum550.exponent
    Elkies28.K28Z021.datum548.root Elkies28.K28Z021.datum549.root Elkies28.K28Z021.datum550.root
    68965 68966 68967
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum548 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum548 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum548 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum549 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum549 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum549 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum549 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum549 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum550 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum550 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum550 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68967, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145137) =
      [(68965, 2), (68966, 2), (68967, 2)])

/-- Fully split scalar CSR row 145138, above 870589. -/
theorem row_145138 : ordinaryPi (FullData.A.row (145138 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 870589) := ⟨Elkies28.K28Z021.datum553.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145138 : Fin 149155) 870589
    Elkies28.K28Z021.datum553.translatedRoot Elkies28.K28Z021.datum554.translatedRoot Elkies28.K28Z021.datum555.translatedRoot
    Elkies28.K28Z021.datum553.exponent Elkies28.K28Z021.datum554.exponent Elkies28.K28Z021.datum555.exponent
    Elkies28.K28Z021.datum553.root Elkies28.K28Z021.datum554.root Elkies28.K28Z021.datum555.root
    68970 68971 68972
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum553 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum553 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum553 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum553 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum553 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum554 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum554 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum554 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum554 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum554 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum555 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum555 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum555 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum555 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum555 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68972, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145138) =
      [(68970, 2), (68971, 2), (68972, 2)])

/-- Fully split scalar CSR row 145139, above 870601. -/
theorem row_145139 : ordinaryPi (FullData.A.row (145139 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 870601) := ⟨Elkies28.K28Z021.datum556.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145139 : Fin 149155) 870601
    Elkies28.K28Z021.datum556.translatedRoot Elkies28.K28Z021.datum557.translatedRoot Elkies28.K28Z021.datum558.translatedRoot
    Elkies28.K28Z021.datum556.exponent Elkies28.K28Z021.datum557.exponent Elkies28.K28Z021.datum558.exponent
    Elkies28.K28Z021.datum556.root Elkies28.K28Z021.datum557.root Elkies28.K28Z021.datum558.root
    68973 68974 68975
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum556 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum556 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum556 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum556 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum556 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum557 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum557 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum557 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum558 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum558 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum558 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum558 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum558 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68975, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145139) =
      [(68973, 2), (68974, 2), (68975, 2)])

/-- Fully split scalar CSR row 145140, above 870641. -/
theorem row_145140 : ordinaryPi (FullData.A.row (145140 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 870641) := ⟨Elkies28.K28Z021.datum561.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145140 : Fin 149155) 870641
    Elkies28.K28Z021.datum561.translatedRoot Elkies28.K28Z021.datum562.translatedRoot Elkies28.K28Z021.datum563.translatedRoot
    Elkies28.K28Z021.datum561.exponent Elkies28.K28Z021.datum562.exponent Elkies28.K28Z021.datum563.exponent
    Elkies28.K28Z021.datum561.root Elkies28.K28Z021.datum562.root Elkies28.K28Z021.datum563.root
    68978 68979 68980
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum561 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum561 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum561 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum561 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum561 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum562 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum562 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum562 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum563 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum563 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum563 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68980, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145140) =
      [(68978, 2), (68979, 2), (68980, 2)])

/-- Fully split scalar CSR row 145141, above 870743. -/
theorem row_145141 : ordinaryPi (FullData.A.row (145141 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 870743) := ⟨Elkies28.K28Z021.datum568.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145141 : Fin 149155) 870743
    Elkies28.K28Z021.datum568.translatedRoot Elkies28.K28Z021.datum569.translatedRoot Elkies28.K28Z021.datum570.translatedRoot
    Elkies28.K28Z021.datum568.exponent Elkies28.K28Z021.datum569.exponent Elkies28.K28Z021.datum570.exponent
    Elkies28.K28Z021.datum568.root Elkies28.K28Z021.datum569.root Elkies28.K28Z021.datum570.root
    68985 68986 68987
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum568 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum568 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum568 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum568 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum568 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum569 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum569 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum569 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum569 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum569 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68986, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum570 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum570 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum570 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum570 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum570 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68987, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145141) =
      [(68985, 2), (68986, 2), (68987, 2)])

/-- Fully split scalar CSR row 145142, above 870871. -/
theorem row_145142 : ordinaryPi (FullData.A.row (145142 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 870871) := ⟨Elkies28.K28Z021.datum577.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145142 : Fin 149155) 870871
    Elkies28.K28Z021.datum577.translatedRoot Elkies28.K28Z021.datum578.translatedRoot Elkies28.K28Z021.datum579.translatedRoot
    Elkies28.K28Z021.datum577.exponent Elkies28.K28Z021.datum578.exponent Elkies28.K28Z021.datum579.exponent
    Elkies28.K28Z021.datum577.root Elkies28.K28Z021.datum578.root Elkies28.K28Z021.datum579.root
    68994 68995 68996
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum577 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum577 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum577 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum577 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum577 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum578 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum578 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum578 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum578 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum578 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68995, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum579 ∈ Elkies28.K28C344.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum579 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum579 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum579 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum579 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨68996, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145142) =
      [(68994, 2), (68995, 2), (68996, 2)])

/-- Fully split scalar CSR row 145143, above 870983. -/
theorem row_145143 : ordinaryPi (FullData.A.row (145143 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 870983) := ⟨Elkies28.K28Z021.datum585.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145143 : Fin 149155) 870983
    Elkies28.K28Z021.datum585.translatedRoot Elkies28.K28Z021.datum586.translatedRoot Elkies28.K28Z021.datum587.translatedRoot
    Elkies28.K28Z021.datum585.exponent Elkies28.K28Z021.datum586.exponent Elkies28.K28Z021.datum587.exponent
    Elkies28.K28Z021.datum585.root Elkies28.K28Z021.datum586.root Elkies28.K28Z021.datum587.root
    69002 69003 69004
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum585 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum585 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum585 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum585 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum585 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum586 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum586 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum586 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum586 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum586 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum587 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum587 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum587 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69004, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145143) =
      [(69002, 2), (69003, 2), (69004, 2)])

/-- Fully split scalar CSR row 145144, above 871163. -/
theorem row_145144 : ordinaryPi (FullData.A.row (145144 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 871163) := ⟨Elkies28.K28Z021.datum594.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145144 : Fin 149155) 871163
    Elkies28.K28Z021.datum594.translatedRoot Elkies28.K28Z021.datum595.translatedRoot Elkies28.K28Z021.datum596.translatedRoot
    Elkies28.K28Z021.datum594.exponent Elkies28.K28Z021.datum595.exponent Elkies28.K28Z021.datum596.exponent
    Elkies28.K28Z021.datum594.root Elkies28.K28Z021.datum595.root Elkies28.K28Z021.datum596.root
    69011 69012 69013
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum594 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum594 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum594 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum595 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum595 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum595 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum596 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum596 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum596 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69013, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145144) =
      [(69011, 2), (69012, 2), (69013, 2)])

/-- Fully split scalar CSR row 145145, above 871229. -/
theorem row_145145 : ordinaryPi (FullData.A.row (145145 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 871229) := ⟨Elkies28.K28Z021.datum599.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (145145 : Fin 149155) 871229
    Elkies28.K28Z021.datum599.translatedRoot Elkies28.K28Z021.datum600.translatedRoot Elkies28.K28Z021.datum601.translatedRoot
    Elkies28.K28Z021.datum599.exponent Elkies28.K28Z021.datum600.exponent Elkies28.K28Z021.datum601.exponent
    Elkies28.K28Z021.datum599.root Elkies28.K28Z021.datum600.root Elkies28.K28Z021.datum601.root
    69016 69017 69018
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum599 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum599 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum599 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum599 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum599 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69016, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum600 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum600 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum600 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum600 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum600 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum601 ∈ Elkies28.K28C345.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum601 ∈ Elkies28.K28T00N043.rawData := by
        rw [Elkies28.K28T00N043.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum601 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨69018, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 145145) =
      [(69016, 2), (69017, 2), (69018, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
