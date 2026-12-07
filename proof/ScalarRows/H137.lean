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
/-- Fully split scalar CSR row 147346, above 1048991. -/
theorem row_147346 : ordinaryPi (FullData.A.row (147346 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1048991) := ⟨Elkies28.K28Z034.datum557.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147346 : Fin 149155) 1048991
    Elkies28.K28Z034.datum557.translatedRoot Elkies28.K28Z034.datum558.translatedRoot Elkies28.K28Z034.datum559.translatedRoot
    Elkies28.K28Z034.datum557.exponent Elkies28.K28Z034.datum558.exponent Elkies28.K28Z034.datum559.exponent
    Elkies28.K28Z034.datum557.root Elkies28.K28Z034.datum558.root Elkies28.K28Z034.datum559.root
    81974 81975 81976
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum557 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum557 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum557 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum557 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum557 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum558 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum558 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum558 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum558 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum558 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81975, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum559 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum559 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum559 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum559 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum559 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81976, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147346) =
      [(81974, 2), (81975, 2), (81976, 2)])

/-- Fully split scalar CSR row 147347, above 1049063. -/
theorem row_147347 : ordinaryPi (FullData.A.row (147347 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1049063) := ⟨Elkies28.K28Z034.datum561.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147347 : Fin 149155) 1049063
    Elkies28.K28Z034.datum561.translatedRoot Elkies28.K28Z034.datum562.translatedRoot Elkies28.K28Z034.datum563.translatedRoot
    Elkies28.K28Z034.datum561.exponent Elkies28.K28Z034.datum562.exponent Elkies28.K28Z034.datum563.exponent
    Elkies28.K28Z034.datum561.root Elkies28.K28Z034.datum562.root Elkies28.K28Z034.datum563.root
    81978 81979 81980
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum561 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum561 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum561 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum561 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum561 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum562 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum562 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum562 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum563 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum563 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum563 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81980, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147347) =
      [(81978, 2), (81979, 2), (81980, 2)])

/-- Fully split scalar CSR row 147348, above 1049171. -/
theorem row_147348 : ordinaryPi (FullData.A.row (147348 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1049171) := ⟨Elkies28.K28Z034.datum569.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147348 : Fin 149155) 1049171
    Elkies28.K28Z034.datum569.translatedRoot Elkies28.K28Z034.datum570.translatedRoot Elkies28.K28Z034.datum571.translatedRoot
    Elkies28.K28Z034.datum569.exponent Elkies28.K28Z034.datum570.exponent Elkies28.K28Z034.datum571.exponent
    Elkies28.K28Z034.datum569.root Elkies28.K28Z034.datum570.root Elkies28.K28Z034.datum571.root
    81986 81987 81988
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum569 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum569 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum569 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum569 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum569 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81986, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum570 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum570 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum570 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum570 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum570 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum571 ∈ Elkies28.K28C409.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum571 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum571 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨81988, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147348) =
      [(81986, 2), (81987, 2), (81988, 2)])

/-- Fully split scalar CSR row 147349, above 1049473. -/
theorem row_147349 : ordinaryPi (FullData.A.row (147349 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1049473) := ⟨Elkies28.K28Z034.datum583.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147349 : Fin 149155) 1049473
    Elkies28.K28Z034.datum583.translatedRoot Elkies28.K28Z034.datum584.translatedRoot Elkies28.K28Z034.datum585.translatedRoot
    Elkies28.K28Z034.datum583.exponent Elkies28.K28Z034.datum584.exponent Elkies28.K28Z034.datum585.exponent
    Elkies28.K28Z034.datum583.root Elkies28.K28Z034.datum584.root Elkies28.K28Z034.datum585.root
    82000 82001 82002
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum583 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum583 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum583 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum584 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum584 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum584 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82001, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum585 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum585 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum585 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum585 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum585 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82002, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147349) =
      [(82000, 2), (82001, 2), (82002, 2)])

/-- Fully split scalar CSR row 147350, above 1049549. -/
theorem row_147350 : ordinaryPi (FullData.A.row (147350 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1049549) := ⟨Elkies28.K28Z034.datum593.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147350 : Fin 149155) 1049549
    Elkies28.K28Z034.datum593.translatedRoot Elkies28.K28Z034.datum594.translatedRoot Elkies28.K28Z034.datum595.translatedRoot
    Elkies28.K28Z034.datum593.exponent Elkies28.K28Z034.datum594.exponent Elkies28.K28Z034.datum595.exponent
    Elkies28.K28Z034.datum593.root Elkies28.K28Z034.datum594.root Elkies28.K28Z034.datum595.root
    82010 82011 82012
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum593 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum593 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum593 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum593 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum593 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum594 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum594 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum594 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum594 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum594 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum595 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum595 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum595 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum595 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum595 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82012, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147350) =
      [(82010, 2), (82011, 2), (82012, 2)])

/-- Fully split scalar CSR row 147351, above 1049569. -/
theorem row_147351 : ordinaryPi (FullData.A.row (147351 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1049569) := ⟨Elkies28.K28Z034.datum596.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147351 : Fin 149155) 1049569
    Elkies28.K28Z034.datum596.translatedRoot Elkies28.K28Z034.datum597.translatedRoot Elkies28.K28Z034.datum598.translatedRoot
    Elkies28.K28Z034.datum596.exponent Elkies28.K28Z034.datum597.exponent Elkies28.K28Z034.datum598.exponent
    Elkies28.K28Z034.datum596.root Elkies28.K28Z034.datum597.root Elkies28.K28Z034.datum598.root
    82013 82014 82015
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum596 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum596 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum596 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum596 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum596 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum597 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum597 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum597 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum597 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum597 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum598 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum598 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum598 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum598 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum598 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82015, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147351) =
      [(82013, 2), (82014, 2), (82015, 2)])

/-- Fully split scalar CSR row 147352, above 1049677. -/
theorem row_147352 : ordinaryPi (FullData.A.row (147352 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1049677) := ⟨Elkies28.K28Z034.datum604.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147352 : Fin 149155) 1049677
    Elkies28.K28Z034.datum604.translatedRoot Elkies28.K28Z034.datum605.translatedRoot Elkies28.K28Z034.datum606.translatedRoot
    Elkies28.K28Z034.datum604.exponent Elkies28.K28Z034.datum605.exponent Elkies28.K28Z034.datum606.exponent
    Elkies28.K28Z034.datum604.root Elkies28.K28Z034.datum605.root Elkies28.K28Z034.datum606.root
    82021 82022 82023
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum604 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum604 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum604 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum604 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum604 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum605 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum605 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum605 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum605 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum605 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum606 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum606 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum606 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum606 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum606 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82023, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147352) =
      [(82021, 2), (82022, 2), (82023, 2)])

/-- Fully split scalar CSR row 147353, above 1049681. -/
theorem row_147353 : ordinaryPi (FullData.A.row (147353 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1049681) := ⟨Elkies28.K28Z034.datum607.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147353 : Fin 149155) 1049681
    Elkies28.K28Z034.datum607.translatedRoot Elkies28.K28Z034.datum608.translatedRoot Elkies28.K28Z034.datum609.translatedRoot
    Elkies28.K28Z034.datum607.exponent Elkies28.K28Z034.datum608.exponent Elkies28.K28Z034.datum609.exponent
    Elkies28.K28Z034.datum607.root Elkies28.K28Z034.datum608.root Elkies28.K28Z034.datum609.root
    82024 82025 82026
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum607 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum607 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum607 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum607 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum607 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum608 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum608 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum608 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum608 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum608 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum609 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum609 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum609 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum609 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum609 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82026, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147353) =
      [(82024, 2), (82025, 2), (82026, 2)])

/-- Fully split scalar CSR row 147354, above 1049773. -/
theorem row_147354 : ordinaryPi (FullData.A.row (147354 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1049773) := ⟨Elkies28.K28Z034.datum614.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147354 : Fin 149155) 1049773
    Elkies28.K28Z034.datum614.translatedRoot Elkies28.K28Z034.datum615.translatedRoot Elkies28.K28Z034.datum616.translatedRoot
    Elkies28.K28Z034.datum614.exponent Elkies28.K28Z034.datum615.exponent Elkies28.K28Z034.datum616.exponent
    Elkies28.K28Z034.datum614.root Elkies28.K28Z034.datum615.root Elkies28.K28Z034.datum616.root
    82031 82032 82033
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum614 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum614 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum614 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum614 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum614 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum615 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum615 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum615 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum615 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum615 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum616 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum616 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum616 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82033, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147354) =
      [(82031, 2), (82032, 2), (82033, 2)])

/-- Fully split scalar CSR row 147355, above 1049833. -/
theorem row_147355 : ordinaryPi (FullData.A.row (147355 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1049833) := ⟨Elkies28.K28Z034.datum620.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147355 : Fin 149155) 1049833
    Elkies28.K28Z034.datum620.translatedRoot Elkies28.K28Z034.datum621.translatedRoot Elkies28.K28Z034.datum622.translatedRoot
    Elkies28.K28Z034.datum620.exponent Elkies28.K28Z034.datum621.exponent Elkies28.K28Z034.datum622.exponent
    Elkies28.K28Z034.datum620.root Elkies28.K28Z034.datum621.root Elkies28.K28Z034.datum622.root
    82037 82038 82039
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum620 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum620 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum620 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum620 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum620 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum621 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum621 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum621 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum622 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum622 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum622 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82039, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147355) =
      [(82037, 2), (82038, 2), (82039, 2)])

/-- Fully split scalar CSR row 147356, above 1050167. -/
theorem row_147356 : ordinaryPi (FullData.A.row (147356 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1050167) := ⟨Elkies28.K28Z034.datum632.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147356 : Fin 149155) 1050167
    Elkies28.K28Z034.datum632.translatedRoot Elkies28.K28Z034.datum633.translatedRoot Elkies28.K28Z034.datum634.translatedRoot
    Elkies28.K28Z034.datum632.exponent Elkies28.K28Z034.datum633.exponent Elkies28.K28Z034.datum634.exponent
    Elkies28.K28Z034.datum632.root Elkies28.K28Z034.datum633.root Elkies28.K28Z034.datum634.root
    82049 82050 82051
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum632 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum632 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum632 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum633 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum633 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum633 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82050, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum634 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum634 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum634 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82051, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147356) =
      [(82049, 2), (82050, 2), (82051, 2)])

/-- Fully split scalar CSR row 147357, above 1050229. -/
theorem row_147357 : ordinaryPi (FullData.A.row (147357 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1050229) := ⟨Elkies28.K28Z034.datum636.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147357 : Fin 149155) 1050229
    Elkies28.K28Z034.datum636.translatedRoot Elkies28.K28Z034.datum637.translatedRoot Elkies28.K28Z034.datum638.translatedRoot
    Elkies28.K28Z034.datum636.exponent Elkies28.K28Z034.datum637.exponent Elkies28.K28Z034.datum638.exponent
    Elkies28.K28Z034.datum636.root Elkies28.K28Z034.datum637.root Elkies28.K28Z034.datum638.root
    82053 82054 82055
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum636 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum636 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum636 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum636 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum636 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum637 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum637 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum637 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum637 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum637 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82054, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum638 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum638 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum638 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum638 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum638 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82055, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147357) =
      [(82053, 2), (82054, 2), (82055, 2)])

/-- Fully split scalar CSR row 147358, above 1050593. -/
theorem row_147358 : ordinaryPi (FullData.A.row (147358 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1050593) := ⟨Elkies28.K28Z034.datum647.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147358 : Fin 149155) 1050593
    Elkies28.K28Z034.datum647.translatedRoot Elkies28.K28Z034.datum648.translatedRoot Elkies28.K28Z034.datum649.translatedRoot
    Elkies28.K28Z034.datum647.exponent Elkies28.K28Z034.datum648.exponent Elkies28.K28Z034.datum649.exponent
    Elkies28.K28Z034.datum647.root Elkies28.K28Z034.datum648.root Elkies28.K28Z034.datum649.root
    82064 82065 82066
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum647 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum647 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum647 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum647 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum647 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum648 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum648 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum648 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum648 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum648 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum649 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum649 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum649 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum649 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum649 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82066, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147358) =
      [(82064, 2), (82065, 2), (82066, 2)])

/-- Fully split scalar CSR row 147359, above 1050631. -/
theorem row_147359 : ordinaryPi (FullData.A.row (147359 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1050631) := ⟨Elkies28.K28Z034.datum651.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147359 : Fin 149155) 1050631
    Elkies28.K28Z034.datum651.translatedRoot Elkies28.K28Z034.datum652.translatedRoot Elkies28.K28Z034.datum653.translatedRoot
    Elkies28.K28Z034.datum651.exponent Elkies28.K28Z034.datum652.exponent Elkies28.K28Z034.datum653.exponent
    Elkies28.K28Z034.datum651.root Elkies28.K28Z034.datum652.root Elkies28.K28Z034.datum653.root
    82068 82069 82070
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum651 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum651 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum651 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum651 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum651 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82068, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum652 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum652 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum652 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum653 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum653 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum653 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82070, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147359) =
      [(82068, 2), (82069, 2), (82070, 2)])

/-- Fully split scalar CSR row 147360, above 1050739. -/
theorem row_147360 : ordinaryPi (FullData.A.row (147360 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1050739) := ⟨Elkies28.K28Z034.datum657.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147360 : Fin 149155) 1050739
    Elkies28.K28Z034.datum657.translatedRoot Elkies28.K28Z034.datum658.translatedRoot Elkies28.K28Z034.datum659.translatedRoot
    Elkies28.K28Z034.datum657.exponent Elkies28.K28Z034.datum658.exponent Elkies28.K28Z034.datum659.exponent
    Elkies28.K28Z034.datum657.root Elkies28.K28Z034.datum658.root Elkies28.K28Z034.datum659.root
    82074 82075 82076
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum657 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum657 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum657 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum657 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum657 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum658 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum658 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum658 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum658 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum658 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum659 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum659 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum659 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum659 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum659 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82076, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147360) =
      [(82074, 2), (82075, 2), (82076, 2)])

/-- Fully split scalar CSR row 147361, above 1050781. -/
theorem row_147361 : ordinaryPi (FullData.A.row (147361 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1050781) := ⟨Elkies28.K28Z034.datum662.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147361 : Fin 149155) 1050781
    Elkies28.K28Z034.datum662.translatedRoot Elkies28.K28Z034.datum663.translatedRoot Elkies28.K28Z034.datum664.translatedRoot
    Elkies28.K28Z034.datum662.exponent Elkies28.K28Z034.datum663.exponent Elkies28.K28Z034.datum664.exponent
    Elkies28.K28Z034.datum662.root Elkies28.K28Z034.datum663.root Elkies28.K28Z034.datum664.root
    82079 82080 82081
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum662 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum662 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum662 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum662 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum662 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum663 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum663 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum663 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum663 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum663 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum664 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum664 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum664 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum664 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum664 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82081, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147361) =
      [(82079, 2), (82080, 2), (82081, 2)])

/-- Fully split scalar CSR row 147362, above 1050817. -/
theorem row_147362 : ordinaryPi (FullData.A.row (147362 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1050817) := ⟨Elkies28.K28Z034.datum666.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147362 : Fin 149155) 1050817
    Elkies28.K28Z034.datum666.translatedRoot Elkies28.K28Z034.datum667.translatedRoot Elkies28.K28Z034.datum668.translatedRoot
    Elkies28.K28Z034.datum666.exponent Elkies28.K28Z034.datum667.exponent Elkies28.K28Z034.datum668.exponent
    Elkies28.K28Z034.datum666.root Elkies28.K28Z034.datum667.root Elkies28.K28Z034.datum668.root
    82083 82084 82085
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum666 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum666 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum666 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum666 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum666 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum667 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum667 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum667 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum667 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum667 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum668 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum668 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum668 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82085, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147362) =
      [(82083, 2), (82084, 2), (82085, 2)])

/-- Fully split scalar CSR row 147363, above 1050887. -/
theorem row_147363 : ordinaryPi (FullData.A.row (147363 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1050887) := ⟨Elkies28.K28Z034.datum670.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147363 : Fin 149155) 1050887
    Elkies28.K28Z034.datum670.translatedRoot Elkies28.K28Z034.datum671.translatedRoot Elkies28.K28Z034.datum672.translatedRoot
    Elkies28.K28Z034.datum670.exponent Elkies28.K28Z034.datum671.exponent Elkies28.K28Z034.datum672.exponent
    Elkies28.K28Z034.datum670.root Elkies28.K28Z034.datum671.root Elkies28.K28Z034.datum672.root
    82087 82088 82089
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum670 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum670 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum670 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum671 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum671 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum671 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum671 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum671 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum672 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum672 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum672 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum672 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum672 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82089, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147363) =
      [(82087, 2), (82088, 2), (82089, 2)])

/-- Fully split scalar CSR row 147364, above 1050901. -/
theorem row_147364 : ordinaryPi (FullData.A.row (147364 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1050901) := ⟨Elkies28.K28Z034.datum674.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147364 : Fin 149155) 1050901
    Elkies28.K28Z034.datum674.translatedRoot Elkies28.K28Z034.datum675.translatedRoot Elkies28.K28Z034.datum676.translatedRoot
    Elkies28.K28Z034.datum674.exponent Elkies28.K28Z034.datum675.exponent Elkies28.K28Z034.datum676.exponent
    Elkies28.K28Z034.datum674.root Elkies28.K28Z034.datum675.root Elkies28.K28Z034.datum676.root
    82091 82092 82093
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum674 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum674 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum674 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum675 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum675 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum675 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum676 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum676 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum676 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum676 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum676 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82093, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147364) =
      [(82091, 2), (82092, 2), (82093, 2)])

/-- Fully split scalar CSR row 147365, above 1050977. -/
theorem row_147365 : ordinaryPi (FullData.A.row (147365 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1050977) := ⟨Elkies28.K28Z034.datum680.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147365 : Fin 149155) 1050977
    Elkies28.K28Z034.datum680.translatedRoot Elkies28.K28Z034.datum681.translatedRoot Elkies28.K28Z034.datum682.translatedRoot
    Elkies28.K28Z034.datum680.exponent Elkies28.K28Z034.datum681.exponent Elkies28.K28Z034.datum682.exponent
    Elkies28.K28Z034.datum680.root Elkies28.K28Z034.datum681.root Elkies28.K28Z034.datum682.root
    82097 82098 82099
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum680 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum680 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum680 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum681 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum681 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum681 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum681 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum681 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum682 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum682 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum682 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82099, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147365) =
      [(82097, 2), (82098, 2), (82099, 2)])

/-- Fully split scalar CSR row 147366, above 1051003. -/
theorem row_147366 : ordinaryPi (FullData.A.row (147366 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1051003) := ⟨Elkies28.K28Z034.datum683.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147366 : Fin 149155) 1051003
    Elkies28.K28Z034.datum683.translatedRoot Elkies28.K28Z034.datum684.translatedRoot Elkies28.K28Z034.datum685.translatedRoot
    Elkies28.K28Z034.datum683.exponent Elkies28.K28Z034.datum684.exponent Elkies28.K28Z034.datum685.exponent
    Elkies28.K28Z034.datum683.root Elkies28.K28Z034.datum684.root Elkies28.K28Z034.datum685.root
    82100 82101 82102
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum683 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum683 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum683 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum683 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum683 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum684 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum684 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum684 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum684 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum684 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum685 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum685 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum685 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82102, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147366) =
      [(82100, 2), (82101, 2), (82102, 2)])

/-- Fully split scalar CSR row 147367, above 1051009. -/
theorem row_147367 : ordinaryPi (FullData.A.row (147367 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1051009) := ⟨Elkies28.K28Z034.datum687.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147367 : Fin 149155) 1051009
    Elkies28.K28Z034.datum687.translatedRoot Elkies28.K28Z034.datum688.translatedRoot Elkies28.K28Z034.datum689.translatedRoot
    Elkies28.K28Z034.datum687.exponent Elkies28.K28Z034.datum688.exponent Elkies28.K28Z034.datum689.exponent
    Elkies28.K28Z034.datum687.root Elkies28.K28Z034.datum688.root Elkies28.K28Z034.datum689.root
    82104 82105 82106
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum687 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum687 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum687 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum688 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum688 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum688 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum688 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum688 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum689 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum689 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum689 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum689 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum689 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82106, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147367) =
      [(82104, 2), (82105, 2), (82106, 2)])

/-- Fully split scalar CSR row 147368, above 1051051. -/
theorem row_147368 : ordinaryPi (FullData.A.row (147368 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1051051) := ⟨Elkies28.K28Z034.datum691.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147368 : Fin 149155) 1051051
    Elkies28.K28Z034.datum691.translatedRoot Elkies28.K28Z034.datum692.translatedRoot Elkies28.K28Z034.datum693.translatedRoot
    Elkies28.K28Z034.datum691.exponent Elkies28.K28Z034.datum692.exponent Elkies28.K28Z034.datum693.exponent
    Elkies28.K28Z034.datum691.root Elkies28.K28Z034.datum692.root Elkies28.K28Z034.datum693.root
    82108 82109 82110
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum691 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum691 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum691 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum691 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum691 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum692 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum692 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum692 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum693 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum693 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum693 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82110, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147368) =
      [(82108, 2), (82109, 2), (82110, 2)])

/-- Fully split scalar CSR row 147369, above 1051157. -/
theorem row_147369 : ordinaryPi (FullData.A.row (147369 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1051157) := ⟨Elkies28.K28Z034.datum697.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147369 : Fin 149155) 1051157
    Elkies28.K28Z034.datum697.translatedRoot Elkies28.K28Z034.datum698.translatedRoot Elkies28.K28Z034.datum699.translatedRoot
    Elkies28.K28Z034.datum697.exponent Elkies28.K28Z034.datum698.exponent Elkies28.K28Z034.datum699.exponent
    Elkies28.K28Z034.datum697.root Elkies28.K28Z034.datum698.root Elkies28.K28Z034.datum699.root
    82114 82115 82116
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum697 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum697 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum697 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum698 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum698 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum698 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum698 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum698 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum699 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum699 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum699 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82116, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147369) =
      [(82114, 2), (82115, 2), (82116, 2)])

/-- Fully split scalar CSR row 147370, above 1051247. -/
theorem row_147370 : ordinaryPi (FullData.A.row (147370 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1051247) := ⟨Elkies28.K28Z034.datum702.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147370 : Fin 149155) 1051247
    Elkies28.K28Z034.datum702.translatedRoot Elkies28.K28Z034.datum703.translatedRoot Elkies28.K28Z034.datum704.translatedRoot
    Elkies28.K28Z034.datum702.exponent Elkies28.K28Z034.datum703.exponent Elkies28.K28Z034.datum704.exponent
    Elkies28.K28Z034.datum702.root Elkies28.K28Z034.datum703.root Elkies28.K28Z034.datum704.root
    82119 82120 82121
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum702 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum702 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum702 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum702 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum702 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum703 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum703 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum703 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum703 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum703 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum704 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum704 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum704 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum704 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum704 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82121, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147370) =
      [(82119, 2), (82120, 2), (82121, 2)])

/-- Fully split scalar CSR row 147371, above 1051283. -/
theorem row_147371 : ordinaryPi (FullData.A.row (147371 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1051283) := ⟨Elkies28.K28Z034.datum706.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147371 : Fin 149155) 1051283
    Elkies28.K28Z034.datum706.translatedRoot Elkies28.K28Z034.datum707.translatedRoot Elkies28.K28Z034.datum708.translatedRoot
    Elkies28.K28Z034.datum706.exponent Elkies28.K28Z034.datum707.exponent Elkies28.K28Z034.datum708.exponent
    Elkies28.K28Z034.datum706.root Elkies28.K28Z034.datum707.root Elkies28.K28Z034.datum708.root
    82123 82124 82125
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum706 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum706 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum706 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum706 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum706 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum707 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum707 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum707 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum707 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum707 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum708 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum708 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum708 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum708 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum708 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82125, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147371) =
      [(82123, 2), (82124, 2), (82125, 2)])

/-- Fully split scalar CSR row 147372, above 1051301. -/
theorem row_147372 : ordinaryPi (FullData.A.row (147372 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1051301) := ⟨Elkies28.K28Z034.datum710.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147372 : Fin 149155) 1051301
    Elkies28.K28Z034.datum710.translatedRoot Elkies28.K28Z034.datum711.translatedRoot Elkies28.K28Z034.datum712.translatedRoot
    Elkies28.K28Z034.datum710.exponent Elkies28.K28Z034.datum711.exponent Elkies28.K28Z034.datum712.exponent
    Elkies28.K28Z034.datum710.root Elkies28.K28Z034.datum711.root Elkies28.K28Z034.datum712.root
    82127 82128 82129
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum710 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum710 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum710 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum711 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum711 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum711 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum712 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum712 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum712 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82129, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147372) =
      [(82127, 2), (82128, 2), (82129, 2)])

/-- Fully split scalar CSR row 147373, above 1051313. -/
theorem row_147373 : ordinaryPi (FullData.A.row (147373 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1051313) := ⟨Elkies28.K28Z034.datum713.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147373 : Fin 149155) 1051313
    Elkies28.K28Z034.datum713.translatedRoot Elkies28.K28Z034.datum714.translatedRoot Elkies28.K28Z034.datum715.translatedRoot
    Elkies28.K28Z034.datum713.exponent Elkies28.K28Z034.datum714.exponent Elkies28.K28Z034.datum715.exponent
    Elkies28.K28Z034.datum713.root Elkies28.K28Z034.datum714.root Elkies28.K28Z034.datum715.root
    82130 82131 82132
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum713 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum713 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum713 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum713 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum713 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum714 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum714 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum714 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum714 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum714 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum715 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum715 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum715 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum715 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum715 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82132, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147373) =
      [(82130, 2), (82131, 2), (82132, 2)])

/-- Fully split scalar CSR row 147374, above 1051319. -/
theorem row_147374 : ordinaryPi (FullData.A.row (147374 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1051319) := ⟨Elkies28.K28Z034.datum716.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147374 : Fin 149155) 1051319
    Elkies28.K28Z034.datum716.translatedRoot Elkies28.K28Z034.datum717.translatedRoot Elkies28.K28Z034.datum718.translatedRoot
    Elkies28.K28Z034.datum716.exponent Elkies28.K28Z034.datum717.exponent Elkies28.K28Z034.datum718.exponent
    Elkies28.K28Z034.datum716.root Elkies28.K28Z034.datum717.root Elkies28.K28Z034.datum718.root
    82133 82134 82135
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum716 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum716 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum716 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum716 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum716 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum717 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum717 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum717 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum717 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum717 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum718 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum718 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum718 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum718 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum718 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82135, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147374) =
      [(82133, 2), (82134, 2), (82135, 2)])

/-- Fully split scalar CSR row 147375, above 1051373. -/
theorem row_147375 : ordinaryPi (FullData.A.row (147375 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1051373) := ⟨Elkies28.K28Z034.datum720.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147375 : Fin 149155) 1051373
    Elkies28.K28Z034.datum720.translatedRoot Elkies28.K28Z034.datum721.translatedRoot Elkies28.K28Z034.datum722.translatedRoot
    Elkies28.K28Z034.datum720.exponent Elkies28.K28Z034.datum721.exponent Elkies28.K28Z034.datum722.exponent
    Elkies28.K28Z034.datum720.root Elkies28.K28Z034.datum721.root Elkies28.K28Z034.datum722.root
    82137 82138 82139
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum720 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum720 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum720 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum720 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum720 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82137, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum721 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum721 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum721 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum721 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum721 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum722 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum722 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum722 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum722 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum722 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82139, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147375) =
      [(82137, 2), (82138, 2), (82139, 2)])

/-- Fully split scalar CSR row 147376, above 1051409. -/
theorem row_147376 : ordinaryPi (FullData.A.row (147376 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1051409) := ⟨Elkies28.K28Z034.datum724.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147376 : Fin 149155) 1051409
    Elkies28.K28Z034.datum724.translatedRoot Elkies28.K28Z034.datum725.translatedRoot Elkies28.K28Z034.datum726.translatedRoot
    Elkies28.K28Z034.datum724.exponent Elkies28.K28Z034.datum725.exponent Elkies28.K28Z034.datum726.exponent
    Elkies28.K28Z034.datum724.root Elkies28.K28Z034.datum725.root Elkies28.K28Z034.datum726.root
    82141 82142 82143
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum724 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum724 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum724 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum724 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum724 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum725 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum725 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum725 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum725 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum725 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum726 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum726 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum726 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum726 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum726 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82143, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147376) =
      [(82141, 2), (82142, 2), (82143, 2)])

/-- Fully split scalar CSR row 147377, above 1051553. -/
theorem row_147377 : ordinaryPi (FullData.A.row (147377 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1051553) := ⟨Elkies28.K28Z034.datum732.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147377 : Fin 149155) 1051553
    Elkies28.K28Z034.datum732.translatedRoot Elkies28.K28Z034.datum733.translatedRoot Elkies28.K28Z034.datum734.translatedRoot
    Elkies28.K28Z034.datum732.exponent Elkies28.K28Z034.datum733.exponent Elkies28.K28Z034.datum734.exponent
    Elkies28.K28Z034.datum732.root Elkies28.K28Z034.datum733.root Elkies28.K28Z034.datum734.root
    82149 82150 82151
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum732 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum732 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum732 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum732 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum732 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum733 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum733 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum733 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum733 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum733 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum734 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum734 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum734 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum734 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum734 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82151, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147377) =
      [(82149, 2), (82150, 2), (82151, 2)])

/-- Fully split scalar CSR row 147378, above 1051607. -/
theorem row_147378 : ordinaryPi (FullData.A.row (147378 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1051607) := ⟨Elkies28.K28Z034.datum738.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147378 : Fin 149155) 1051607
    Elkies28.K28Z034.datum738.translatedRoot Elkies28.K28Z034.datum739.translatedRoot Elkies28.K28Z034.datum740.translatedRoot
    Elkies28.K28Z034.datum738.exponent Elkies28.K28Z034.datum739.exponent Elkies28.K28Z034.datum740.exponent
    Elkies28.K28Z034.datum738.root Elkies28.K28Z034.datum739.root Elkies28.K28Z034.datum740.root
    82155 82156 82157
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum738 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum738 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum738 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum738 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum738 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82155, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum739 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum739 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum739 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum739 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum739 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82156, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum740 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum740 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum740 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum740 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum740 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82157, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147378) =
      [(82155, 2), (82156, 2), (82157, 2)])

/-- Fully split scalar CSR row 147379, above 1051619. -/
theorem row_147379 : ordinaryPi (FullData.A.row (147379 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1051619) := ⟨Elkies28.K28Z034.datum741.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147379 : Fin 149155) 1051619
    Elkies28.K28Z034.datum741.translatedRoot Elkies28.K28Z034.datum742.translatedRoot Elkies28.K28Z034.datum743.translatedRoot
    Elkies28.K28Z034.datum741.exponent Elkies28.K28Z034.datum742.exponent Elkies28.K28Z034.datum743.exponent
    Elkies28.K28Z034.datum741.root Elkies28.K28Z034.datum742.root Elkies28.K28Z034.datum743.root
    82158 82159 82160
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum741 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum741 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum741 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum741 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum741 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum742 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum742 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum742 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum742 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum742 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82159, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum743 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum743 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum743 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum743 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum743 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82160, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147379) =
      [(82158, 2), (82159, 2), (82160, 2)])

/-- Fully split scalar CSR row 147380, above 1051621. -/
theorem row_147380 : ordinaryPi (FullData.A.row (147380 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1051621) := ⟨Elkies28.K28Z034.datum744.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147380 : Fin 149155) 1051621
    Elkies28.K28Z034.datum744.translatedRoot Elkies28.K28Z034.datum745.translatedRoot Elkies28.K28Z034.datum746.translatedRoot
    Elkies28.K28Z034.datum744.exponent Elkies28.K28Z034.datum745.exponent Elkies28.K28Z034.datum746.exponent
    Elkies28.K28Z034.datum744.root Elkies28.K28Z034.datum745.root Elkies28.K28Z034.datum746.root
    82161 82162 82163
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum744 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum744 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum744 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum744 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum744 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum745 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum745 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum745 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum745 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum745 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum746 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum746 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum746 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82163, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147380) =
      [(82161, 2), (82162, 2), (82163, 2)])

/-- Fully split scalar CSR row 147381, above 1051781. -/
theorem row_147381 : ordinaryPi (FullData.A.row (147381 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1051781) := ⟨Elkies28.K28Z034.datum754.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147381 : Fin 149155) 1051781
    Elkies28.K28Z034.datum754.translatedRoot Elkies28.K28Z034.datum755.translatedRoot Elkies28.K28Z034.datum756.translatedRoot
    Elkies28.K28Z034.datum754.exponent Elkies28.K28Z034.datum755.exponent Elkies28.K28Z034.datum756.exponent
    Elkies28.K28Z034.datum754.root Elkies28.K28Z034.datum755.root Elkies28.K28Z034.datum756.root
    82171 82172 82173
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum754 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum754 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum754 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum754 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum754 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum755 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum755 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum755 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum755 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum755 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum756 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum756 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum756 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum756 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum756 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82173, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147381) =
      [(82171, 2), (82172, 2), (82173, 2)])

/-- Fully split scalar CSR row 147382, above 1051829. -/
theorem row_147382 : ordinaryPi (FullData.A.row (147382 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1051829) := ⟨Elkies28.K28Z034.datum759.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147382 : Fin 149155) 1051829
    Elkies28.K28Z034.datum759.translatedRoot Elkies28.K28Z034.datum760.translatedRoot Elkies28.K28Z034.datum761.translatedRoot
    Elkies28.K28Z034.datum759.exponent Elkies28.K28Z034.datum760.exponent Elkies28.K28Z034.datum761.exponent
    Elkies28.K28Z034.datum759.root Elkies28.K28Z034.datum760.root Elkies28.K28Z034.datum761.root
    82176 82177 82178
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum759 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum759 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum759 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum759 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum759 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum760 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum760 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum760 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum760 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum760 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum761 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum761 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum761 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82178, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147382) =
      [(82176, 2), (82177, 2), (82178, 2)])

/-- Fully split scalar CSR row 147383, above 1051849. -/
theorem row_147383 : ordinaryPi (FullData.A.row (147383 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1051849) := ⟨Elkies28.K28Z034.datum763.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147383 : Fin 149155) 1051849
    Elkies28.K28Z034.datum763.translatedRoot Elkies28.K28Z034.datum764.translatedRoot Elkies28.K28Z034.datum765.translatedRoot
    Elkies28.K28Z034.datum763.exponent Elkies28.K28Z034.datum764.exponent Elkies28.K28Z034.datum765.exponent
    Elkies28.K28Z034.datum763.root Elkies28.K28Z034.datum764.root Elkies28.K28Z034.datum765.root
    82180 82181 82182
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum763 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum763 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum763 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82180, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum764 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum764 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum764 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum764 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum764 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82181, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum765 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum765 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum765 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum765 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum765 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82182, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147383) =
      [(82180, 2), (82181, 2), (82182, 2)])

/-- Fully split scalar CSR row 147384, above 1051957. -/
theorem row_147384 : ordinaryPi (FullData.A.row (147384 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1051957) := ⟨Elkies28.K28Z034.datum771.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147384 : Fin 149155) 1051957
    Elkies28.K28Z034.datum771.translatedRoot Elkies28.K28Z034.datum772.translatedRoot Elkies28.K28Z034.datum773.translatedRoot
    Elkies28.K28Z034.datum771.exponent Elkies28.K28Z034.datum772.exponent Elkies28.K28Z034.datum773.exponent
    Elkies28.K28Z034.datum771.root Elkies28.K28Z034.datum772.root Elkies28.K28Z034.datum773.root
    82188 82189 82190
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum771 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum771 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum771 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum771 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum771 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum772 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum772 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum772 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum772 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum772 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum773 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum773 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum773 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82190, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147384) =
      [(82188, 2), (82189, 2), (82190, 2)])

/-- Fully split scalar CSR row 147385, above 1052063. -/
theorem row_147385 : ordinaryPi (FullData.A.row (147385 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1052063) := ⟨Elkies28.K28Z034.datum780.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147385 : Fin 149155) 1052063
    Elkies28.K28Z034.datum780.translatedRoot Elkies28.K28Z034.datum781.translatedRoot Elkies28.K28Z034.datum782.translatedRoot
    Elkies28.K28Z034.datum780.exponent Elkies28.K28Z034.datum781.exponent Elkies28.K28Z034.datum782.exponent
    Elkies28.K28Z034.datum780.root Elkies28.K28Z034.datum781.root Elkies28.K28Z034.datum782.root
    82197 82198 82199
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum780 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum780 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum780 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum781 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum781 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum781 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum782 ∈ Elkies28.K28C410.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum782 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum782 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum782 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum782 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82199, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147385) =
      [(82197, 2), (82198, 2), (82199, 2)])

/-- Fully split scalar CSR row 147386, above 1052203. -/
theorem row_147386 : ordinaryPi (FullData.A.row (147386 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1052203) := ⟨Elkies28.K28Z034.datum787.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147386 : Fin 149155) 1052203
    Elkies28.K28Z034.datum787.translatedRoot Elkies28.K28Z034.datum788.translatedRoot Elkies28.K28Z034.datum789.translatedRoot
    Elkies28.K28Z034.datum787.exponent Elkies28.K28Z034.datum788.exponent Elkies28.K28Z034.datum789.exponent
    Elkies28.K28Z034.datum787.root Elkies28.K28Z034.datum788.root Elkies28.K28Z034.datum789.root
    82204 82205 82206
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum787 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum787 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum787 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum787 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum787 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82204, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum788 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum788 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum788 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum788 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum788 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum789 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum789 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum789 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82206, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147386) =
      [(82204, 2), (82205, 2), (82206, 2)])

/-- Fully split scalar CSR row 147387, above 1052221. -/
theorem row_147387 : ordinaryPi (FullData.A.row (147387 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1052221) := ⟨Elkies28.K28Z034.datum790.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147387 : Fin 149155) 1052221
    Elkies28.K28Z034.datum790.translatedRoot Elkies28.K28Z034.datum791.translatedRoot Elkies28.K28Z034.datum792.translatedRoot
    Elkies28.K28Z034.datum790.exponent Elkies28.K28Z034.datum791.exponent Elkies28.K28Z034.datum792.exponent
    Elkies28.K28Z034.datum790.root Elkies28.K28Z034.datum791.root Elkies28.K28Z034.datum792.root
    82207 82208 82209
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum790 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum790 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum790 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum790 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum790 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum791 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum791 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum791 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum791 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum791 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum792 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum792 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum792 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82209, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147387) =
      [(82207, 2), (82208, 2), (82209, 2)])

/-- Fully split scalar CSR row 147388, above 1052281. -/
theorem row_147388 : ordinaryPi (FullData.A.row (147388 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1052281) := ⟨Elkies28.K28Z034.datum796.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147388 : Fin 149155) 1052281
    Elkies28.K28Z034.datum796.translatedRoot Elkies28.K28Z034.datum797.translatedRoot Elkies28.K28Z034.datum798.translatedRoot
    Elkies28.K28Z034.datum796.exponent Elkies28.K28Z034.datum797.exponent Elkies28.K28Z034.datum798.exponent
    Elkies28.K28Z034.datum796.root Elkies28.K28Z034.datum797.root Elkies28.K28Z034.datum798.root
    82213 82214 82215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum796 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum796 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum796 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum797 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum797 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum797 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum798 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum798 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum798 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147388) =
      [(82213, 2), (82214, 2), (82215, 2)])

/-- Fully split scalar CSR row 147389, above 1052287. -/
theorem row_147389 : ordinaryPi (FullData.A.row (147389 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1052287) := ⟨Elkies28.K28Z034.datum799.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147389 : Fin 149155) 1052287
    Elkies28.K28Z034.datum799.translatedRoot Elkies28.K28Z034.datum800.translatedRoot Elkies28.K28Z034.datum801.translatedRoot
    Elkies28.K28Z034.datum799.exponent Elkies28.K28Z034.datum800.exponent Elkies28.K28Z034.datum801.exponent
    Elkies28.K28Z034.datum799.root Elkies28.K28Z034.datum800.root Elkies28.K28Z034.datum801.root
    82216 82217 82218
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum799 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum799 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum799 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum799 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum799 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum800 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum800 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum800 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum800 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum800 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum801 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum801 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum801 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum801 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum801 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82218, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147389) =
      [(82216, 2), (82217, 2), (82218, 2)])

/-- Fully split scalar CSR row 147390, above 1052489. -/
theorem row_147390 : ordinaryPi (FullData.A.row (147390 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1052489) := ⟨Elkies28.K28Z034.datum809.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147390 : Fin 149155) 1052489
    Elkies28.K28Z034.datum809.translatedRoot Elkies28.K28Z034.datum810.translatedRoot Elkies28.K28Z034.datum811.translatedRoot
    Elkies28.K28Z034.datum809.exponent Elkies28.K28Z034.datum810.exponent Elkies28.K28Z034.datum811.exponent
    Elkies28.K28Z034.datum809.root Elkies28.K28Z034.datum810.root Elkies28.K28Z034.datum811.root
    82226 82227 82228
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum809 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum809 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum809 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum809 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum809 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum810 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum810 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum810 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum810 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum810 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum811 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum811 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum811 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum811 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum811 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82228, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147390) =
      [(82226, 2), (82227, 2), (82228, 2)])

/-- Fully split scalar CSR row 147391, above 1052533. -/
theorem row_147391 : ordinaryPi (FullData.A.row (147391 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1052533) := ⟨Elkies28.K28Z034.datum813.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147391 : Fin 149155) 1052533
    Elkies28.K28Z034.datum813.translatedRoot Elkies28.K28Z034.datum814.translatedRoot Elkies28.K28Z034.datum815.translatedRoot
    Elkies28.K28Z034.datum813.exponent Elkies28.K28Z034.datum814.exponent Elkies28.K28Z034.datum815.exponent
    Elkies28.K28Z034.datum813.root Elkies28.K28Z034.datum814.root Elkies28.K28Z034.datum815.root
    82230 82231 82232
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum813 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum813 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum813 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum813 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum813 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum814 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum814 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum814 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum814 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum814 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum815 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum815 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum815 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum815 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum815 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82232, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147391) =
      [(82230, 2), (82231, 2), (82232, 2)])

/-- Fully split scalar CSR row 147392, above 1052551. -/
theorem row_147392 : ordinaryPi (FullData.A.row (147392 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1052551) := ⟨Elkies28.K28Z034.datum817.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147392 : Fin 149155) 1052551
    Elkies28.K28Z034.datum817.translatedRoot Elkies28.K28Z034.datum818.translatedRoot Elkies28.K28Z034.datum819.translatedRoot
    Elkies28.K28Z034.datum817.exponent Elkies28.K28Z034.datum818.exponent Elkies28.K28Z034.datum819.exponent
    Elkies28.K28Z034.datum817.root Elkies28.K28Z034.datum818.root Elkies28.K28Z034.datum819.root
    82234 82235 82236
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum817 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum817 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum817 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum817 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum817 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum818 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum818 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum818 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum818 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum818 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82235, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum819 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum819 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum819 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum819 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum819 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82236, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147392) =
      [(82234, 2), (82235, 2), (82236, 2)])

/-- Fully split scalar CSR row 147393, above 1052561. -/
theorem row_147393 : ordinaryPi (FullData.A.row (147393 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1052561) := ⟨Elkies28.K28Z034.datum820.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147393 : Fin 149155) 1052561
    Elkies28.K28Z034.datum820.translatedRoot Elkies28.K28Z034.datum821.translatedRoot Elkies28.K28Z034.datum822.translatedRoot
    Elkies28.K28Z034.datum820.exponent Elkies28.K28Z034.datum821.exponent Elkies28.K28Z034.datum822.exponent
    Elkies28.K28Z034.datum820.root Elkies28.K28Z034.datum821.root Elkies28.K28Z034.datum822.root
    82237 82238 82239
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum820 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum820 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum820 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum820 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum820 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum821 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum821 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum821 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum821 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum821 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum822 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum822 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum822 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum822 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum822 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82239, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147393) =
      [(82237, 2), (82238, 2), (82239, 2)])

/-- Fully split scalar CSR row 147394, above 1052563. -/
theorem row_147394 : ordinaryPi (FullData.A.row (147394 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1052563) := ⟨Elkies28.K28Z034.datum823.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147394 : Fin 149155) 1052563
    Elkies28.K28Z034.datum823.translatedRoot Elkies28.K28Z034.datum824.translatedRoot Elkies28.K28Z034.datum825.translatedRoot
    Elkies28.K28Z034.datum823.exponent Elkies28.K28Z034.datum824.exponent Elkies28.K28Z034.datum825.exponent
    Elkies28.K28Z034.datum823.root Elkies28.K28Z034.datum824.root Elkies28.K28Z034.datum825.root
    82240 82241 82242
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum823 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum823 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum823 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum823 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum823 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum824 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum824 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum824 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum824 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum824 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum825 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum825 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum825 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum825 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum825 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82242, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147394) =
      [(82240, 2), (82241, 2), (82242, 2)])

/-- Fully split scalar CSR row 147395, above 1052573. -/
theorem row_147395 : ordinaryPi (FullData.A.row (147395 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1052573) := ⟨Elkies28.K28Z034.datum827.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147395 : Fin 149155) 1052573
    Elkies28.K28Z034.datum827.translatedRoot Elkies28.K28Z034.datum828.translatedRoot Elkies28.K28Z034.datum829.translatedRoot
    Elkies28.K28Z034.datum827.exponent Elkies28.K28Z034.datum828.exponent Elkies28.K28Z034.datum829.exponent
    Elkies28.K28Z034.datum827.root Elkies28.K28Z034.datum828.root Elkies28.K28Z034.datum829.root
    82244 82245 82246
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum827 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum827 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum827 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum827 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum827 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum828 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum828 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum828 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum829 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum829 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum829 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum829 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum829 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82246, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147395) =
      [(82244, 2), (82245, 2), (82246, 2)])

/-- Fully split scalar CSR row 147396, above 1052609. -/
theorem row_147396 : ordinaryPi (FullData.A.row (147396 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1052609) := ⟨Elkies28.K28Z034.datum830.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147396 : Fin 149155) 1052609
    Elkies28.K28Z034.datum830.translatedRoot Elkies28.K28Z034.datum831.translatedRoot Elkies28.K28Z034.datum832.translatedRoot
    Elkies28.K28Z034.datum830.exponent Elkies28.K28Z034.datum831.exponent Elkies28.K28Z034.datum832.exponent
    Elkies28.K28Z034.datum830.root Elkies28.K28Z034.datum831.root Elkies28.K28Z034.datum832.root
    82247 82248 82249
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum830 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum830 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum830 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum830 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum830 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum831 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum831 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum831 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum831 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum831 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum832 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum832 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum832 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82249, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147396) =
      [(82247, 2), (82248, 2), (82249, 2)])

/-- Fully split scalar CSR row 147397, above 1052707. -/
theorem row_147397 : ordinaryPi (FullData.A.row (147397 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1052707) := ⟨Elkies28.K28Z034.datum834.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147397 : Fin 149155) 1052707
    Elkies28.K28Z034.datum834.translatedRoot Elkies28.K28Z034.datum835.translatedRoot Elkies28.K28Z034.datum836.translatedRoot
    Elkies28.K28Z034.datum834.exponent Elkies28.K28Z034.datum835.exponent Elkies28.K28Z034.datum836.exponent
    Elkies28.K28Z034.datum834.root Elkies28.K28Z034.datum835.root Elkies28.K28Z034.datum836.root
    82251 82252 82253
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum834 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum834 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum834 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum834 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum834 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum835 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum835 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum835 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum835 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum835 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum836 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum836 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum836 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82253, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147397) =
      [(82251, 2), (82252, 2), (82253, 2)])

/-- Fully split scalar CSR row 147398, above 1052797. -/
theorem row_147398 : ordinaryPi (FullData.A.row (147398 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1052797) := ⟨Elkies28.K28Z034.datum841.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147398 : Fin 149155) 1052797
    Elkies28.K28Z034.datum841.translatedRoot Elkies28.K28Z034.datum842.translatedRoot Elkies28.K28Z034.datum843.translatedRoot
    Elkies28.K28Z034.datum841.exponent Elkies28.K28Z034.datum842.exponent Elkies28.K28Z034.datum843.exponent
    Elkies28.K28Z034.datum841.root Elkies28.K28Z034.datum842.root Elkies28.K28Z034.datum843.root
    82258 82259 82260
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum841 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum841 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum841 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum841 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum841 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum842 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum842 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum842 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum842 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum842 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum843 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum843 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum843 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum843 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum843 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82260, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147398) =
      [(82258, 2), (82259, 2), (82260, 2)])

/-- Fully split scalar CSR row 147399, above 1052939. -/
theorem row_147399 : ordinaryPi (FullData.A.row (147399 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1052939) := ⟨Elkies28.K28Z034.datum852.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147399 : Fin 149155) 1052939
    Elkies28.K28Z034.datum852.translatedRoot Elkies28.K28Z034.datum853.translatedRoot Elkies28.K28Z034.datum854.translatedRoot
    Elkies28.K28Z034.datum852.exponent Elkies28.K28Z034.datum853.exponent Elkies28.K28Z034.datum854.exponent
    Elkies28.K28Z034.datum852.root Elkies28.K28Z034.datum853.root Elkies28.K28Z034.datum854.root
    82269 82270 82271
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum852 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum852 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum852 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum852 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum852 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82269, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum853 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum853 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum853 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum853 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum853 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82270, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum854 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum854 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum854 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum854 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum854 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82271, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147399) =
      [(82269, 2), (82270, 2), (82271, 2)])

/-- Fully split scalar CSR row 147400, above 1053007. -/
theorem row_147400 : ordinaryPi (FullData.A.row (147400 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1053007) := ⟨Elkies28.K28Z034.datum856.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147400 : Fin 149155) 1053007
    Elkies28.K28Z034.datum856.translatedRoot Elkies28.K28Z034.datum857.translatedRoot Elkies28.K28Z034.datum858.translatedRoot
    Elkies28.K28Z034.datum856.exponent Elkies28.K28Z034.datum857.exponent Elkies28.K28Z034.datum858.exponent
    Elkies28.K28Z034.datum856.root Elkies28.K28Z034.datum857.root Elkies28.K28Z034.datum858.root
    82273 82274 82275
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum856 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum856 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum856 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum857 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum857 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum857 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum858 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum858 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum858 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82275, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147400) =
      [(82273, 2), (82274, 2), (82275, 2)])

/-- Fully split scalar CSR row 147401, above 1053179. -/
theorem row_147401 : ordinaryPi (FullData.A.row (147401 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1053179) := ⟨Elkies28.K28Z034.datum862.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147401 : Fin 149155) 1053179
    Elkies28.K28Z034.datum862.translatedRoot Elkies28.K28Z034.datum863.translatedRoot Elkies28.K28Z034.datum864.translatedRoot
    Elkies28.K28Z034.datum862.exponent Elkies28.K28Z034.datum863.exponent Elkies28.K28Z034.datum864.exponent
    Elkies28.K28Z034.datum862.root Elkies28.K28Z034.datum863.root Elkies28.K28Z034.datum864.root
    82279 82280 82281
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum862 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum862 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum862 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum862 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum862 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82279, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum863 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum863 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum863 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum863 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum863 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82280, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum864 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum864 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum864 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum864 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum864 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82281, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147401) =
      [(82279, 2), (82280, 2), (82281, 2)])

/-- Fully split scalar CSR row 147402, above 1053197. -/
theorem row_147402 : ordinaryPi (FullData.A.row (147402 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1053197) := ⟨Elkies28.K28Z034.datum866.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147402 : Fin 149155) 1053197
    Elkies28.K28Z034.datum866.translatedRoot Elkies28.K28Z034.datum867.translatedRoot Elkies28.K28Z034.datum868.translatedRoot
    Elkies28.K28Z034.datum866.exponent Elkies28.K28Z034.datum867.exponent Elkies28.K28Z034.datum868.exponent
    Elkies28.K28Z034.datum866.root Elkies28.K28Z034.datum867.root Elkies28.K28Z034.datum868.root
    82283 82284 82285
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum866 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum866 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum866 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum866 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum866 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum867 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum867 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum867 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum867 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum867 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum868 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum868 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum868 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum868 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum868 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82285, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147402) =
      [(82283, 2), (82284, 2), (82285, 2)])

/-- Fully split scalar CSR row 147403, above 1053257. -/
theorem row_147403 : ordinaryPi (FullData.A.row (147403 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1053257) := ⟨Elkies28.K28Z034.datum869.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147403 : Fin 149155) 1053257
    Elkies28.K28Z034.datum869.translatedRoot Elkies28.K28Z034.datum870.translatedRoot Elkies28.K28Z034.datum871.translatedRoot
    Elkies28.K28Z034.datum869.exponent Elkies28.K28Z034.datum870.exponent Elkies28.K28Z034.datum871.exponent
    Elkies28.K28Z034.datum869.root Elkies28.K28Z034.datum870.root Elkies28.K28Z034.datum871.root
    82286 82287 82288
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum869 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum869 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum869 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum869 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum869 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum870 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum870 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum870 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum870 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum870 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum871 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum871 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum871 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82288, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147403) =
      [(82286, 2), (82287, 2), (82288, 2)])

/-- Fully split scalar CSR row 147404, above 1053259. -/
theorem row_147404 : ordinaryPi (FullData.A.row (147404 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1053259) := ⟨Elkies28.K28Z034.datum872.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147404 : Fin 149155) 1053259
    Elkies28.K28Z034.datum872.translatedRoot Elkies28.K28Z034.datum873.translatedRoot Elkies28.K28Z034.datum874.translatedRoot
    Elkies28.K28Z034.datum872.exponent Elkies28.K28Z034.datum873.exponent Elkies28.K28Z034.datum874.exponent
    Elkies28.K28Z034.datum872.root Elkies28.K28Z034.datum873.root Elkies28.K28Z034.datum874.root
    82289 82290 82291
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum872 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum872 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum872 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum873 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum873 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum873 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum873 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum873 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum874 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum874 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum874 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum874 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum874 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82291, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147404) =
      [(82289, 2), (82290, 2), (82291, 2)])

/-- Fully split scalar CSR row 147405, above 1053319. -/
theorem row_147405 : ordinaryPi (FullData.A.row (147405 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1053319) := ⟨Elkies28.K28Z034.datum880.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147405 : Fin 149155) 1053319
    Elkies28.K28Z034.datum880.translatedRoot Elkies28.K28Z034.datum881.translatedRoot Elkies28.K28Z034.datum882.translatedRoot
    Elkies28.K28Z034.datum880.exponent Elkies28.K28Z034.datum881.exponent Elkies28.K28Z034.datum882.exponent
    Elkies28.K28Z034.datum880.root Elkies28.K28Z034.datum881.root Elkies28.K28Z034.datum882.root
    82297 82298 82299
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum880 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum880 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum880 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum881 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum881 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum881 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum881 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum881 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum882 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum882 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum882 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum882 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum882 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82299, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147405) =
      [(82297, 2), (82298, 2), (82299, 2)])

/-- Fully split scalar CSR row 147406, above 1053593. -/
theorem row_147406 : ordinaryPi (FullData.A.row (147406 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1053593) := ⟨Elkies28.K28Z034.datum898.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147406 : Fin 149155) 1053593
    Elkies28.K28Z034.datum898.translatedRoot Elkies28.K28Z034.datum899.translatedRoot Elkies28.K28Z034.datum900.translatedRoot
    Elkies28.K28Z034.datum898.exponent Elkies28.K28Z034.datum899.exponent Elkies28.K28Z034.datum900.exponent
    Elkies28.K28Z034.datum898.root Elkies28.K28Z034.datum899.root Elkies28.K28Z034.datum900.root
    82315 82316 82317
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum898 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum898 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum898 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum898 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum898 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum899 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum899 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum899 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum900 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum900 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum900 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum900 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum900 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82317, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147406) =
      [(82315, 2), (82316, 2), (82317, 2)])

/-- Fully split scalar CSR row 147407, above 1053697. -/
theorem row_147407 : ordinaryPi (FullData.A.row (147407 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1053697) := ⟨Elkies28.K28Z034.datum902.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147407 : Fin 149155) 1053697
    Elkies28.K28Z034.datum902.translatedRoot Elkies28.K28Z034.datum903.translatedRoot Elkies28.K28Z034.datum904.translatedRoot
    Elkies28.K28Z034.datum902.exponent Elkies28.K28Z034.datum903.exponent Elkies28.K28Z034.datum904.exponent
    Elkies28.K28Z034.datum902.root Elkies28.K28Z034.datum903.root Elkies28.K28Z034.datum904.root
    82319 82320 82321
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum902 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum902 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum902 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum902 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum902 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum903 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum903 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum903 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum903 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum903 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum904 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum904 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum904 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum904 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum904 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82321, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147407) =
      [(82319, 2), (82320, 2), (82321, 2)])

/-- Fully split scalar CSR row 147408, above 1054003. -/
theorem row_147408 : ordinaryPi (FullData.A.row (147408 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1054003) := ⟨Elkies28.K28Z034.datum917.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147408 : Fin 149155) 1054003
    Elkies28.K28Z034.datum917.translatedRoot Elkies28.K28Z034.datum918.translatedRoot Elkies28.K28Z034.datum919.translatedRoot
    Elkies28.K28Z034.datum917.exponent Elkies28.K28Z034.datum918.exponent Elkies28.K28Z034.datum919.exponent
    Elkies28.K28Z034.datum917.root Elkies28.K28Z034.datum918.root Elkies28.K28Z034.datum919.root
    82334 82335 82336
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum917 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum917 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum917 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82334, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum918 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum918 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum918 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum919 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum919 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum919 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum919 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum919 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82336, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147408) =
      [(82334, 2), (82335, 2), (82336, 2)])

/-- Fully split scalar CSR row 147409, above 1054073. -/
theorem row_147409 : ordinaryPi (FullData.A.row (147409 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1054073) := ⟨Elkies28.K28Z034.datum925.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147409 : Fin 149155) 1054073
    Elkies28.K28Z034.datum925.translatedRoot Elkies28.K28Z034.datum926.translatedRoot Elkies28.K28Z034.datum927.translatedRoot
    Elkies28.K28Z034.datum925.exponent Elkies28.K28Z034.datum926.exponent Elkies28.K28Z034.datum927.exponent
    Elkies28.K28Z034.datum925.root Elkies28.K28Z034.datum926.root Elkies28.K28Z034.datum927.root
    82342 82343 82344
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum925 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum925 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum925 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum926 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum926 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum926 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum926 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum926 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum927 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum927 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum927 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum927 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum927 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82344, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147409) =
      [(82342, 2), (82343, 2), (82344, 2)])

/-- Fully split scalar CSR row 147410, above 1054091. -/
theorem row_147410 : ordinaryPi (FullData.A.row (147410 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1054091) := ⟨Elkies28.K28Z034.datum928.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147410 : Fin 149155) 1054091
    Elkies28.K28Z034.datum928.translatedRoot Elkies28.K28Z034.datum929.translatedRoot Elkies28.K28Z034.datum930.translatedRoot
    Elkies28.K28Z034.datum928.exponent Elkies28.K28Z034.datum929.exponent Elkies28.K28Z034.datum930.exponent
    Elkies28.K28Z034.datum928.root Elkies28.K28Z034.datum929.root Elkies28.K28Z034.datum930.root
    82345 82346 82347
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum928 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum928 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum928 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum928 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum928 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum929 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum929 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum929 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum930 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum930 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum930 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82347, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147410) =
      [(82345, 2), (82346, 2), (82347, 2)])

/-- Fully split scalar CSR row 147411, above 1054169. -/
theorem row_147411 : ordinaryPi (FullData.A.row (147411 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1054169) := ⟨Elkies28.K28Z034.datum931.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147411 : Fin 149155) 1054169
    Elkies28.K28Z034.datum931.translatedRoot Elkies28.K28Z034.datum932.translatedRoot Elkies28.K28Z034.datum933.translatedRoot
    Elkies28.K28Z034.datum931.exponent Elkies28.K28Z034.datum932.exponent Elkies28.K28Z034.datum933.exponent
    Elkies28.K28Z034.datum931.root Elkies28.K28Z034.datum932.root Elkies28.K28Z034.datum933.root
    82348 82349 82350
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum931 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum931 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum931 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum932 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum932 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum932 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum932 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum932 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82349, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum933 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum933 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum933 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum933 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum933 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82350, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147411) =
      [(82348, 2), (82349, 2), (82350, 2)])

/-- Fully split scalar CSR row 147412, above 1054199. -/
theorem row_147412 : ordinaryPi (FullData.A.row (147412 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1054199) := ⟨Elkies28.K28Z034.datum935.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147412 : Fin 149155) 1054199
    Elkies28.K28Z034.datum935.translatedRoot Elkies28.K28Z034.datum936.translatedRoot Elkies28.K28Z034.datum937.translatedRoot
    Elkies28.K28Z034.datum935.exponent Elkies28.K28Z034.datum936.exponent Elkies28.K28Z034.datum937.exponent
    Elkies28.K28Z034.datum935.root Elkies28.K28Z034.datum936.root Elkies28.K28Z034.datum937.root
    82352 82353 82354
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum935 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum935 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum935 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum935 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum935 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum936 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum936 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum936 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum936 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum936 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum937 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum937 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum937 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum937 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum937 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82354, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147412) =
      [(82352, 2), (82353, 2), (82354, 2)])

/-- Fully split scalar CSR row 147413, above 1054219. -/
theorem row_147413 : ordinaryPi (FullData.A.row (147413 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1054219) := ⟨Elkies28.K28Z034.datum940.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147413 : Fin 149155) 1054219
    Elkies28.K28Z034.datum940.translatedRoot Elkies28.K28Z034.datum941.translatedRoot Elkies28.K28Z034.datum942.translatedRoot
    Elkies28.K28Z034.datum940.exponent Elkies28.K28Z034.datum941.exponent Elkies28.K28Z034.datum942.exponent
    Elkies28.K28Z034.datum940.root Elkies28.K28Z034.datum941.root Elkies28.K28Z034.datum942.root
    82357 82358 82359
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum940 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum940 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum940 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum941 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum941 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum941 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum942 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum942 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum942 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82359, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147413) =
      [(82357, 2), (82358, 2), (82359, 2)])

/-- Fully split scalar CSR row 147414, above 1054243. -/
theorem row_147414 : ordinaryPi (FullData.A.row (147414 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1054243) := ⟨Elkies28.K28Z034.datum943.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147414 : Fin 149155) 1054243
    Elkies28.K28Z034.datum943.translatedRoot Elkies28.K28Z034.datum944.translatedRoot Elkies28.K28Z034.datum945.translatedRoot
    Elkies28.K28Z034.datum943.exponent Elkies28.K28Z034.datum944.exponent Elkies28.K28Z034.datum945.exponent
    Elkies28.K28Z034.datum943.root Elkies28.K28Z034.datum944.root Elkies28.K28Z034.datum945.root
    82360 82361 82362
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum943 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum943 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum943 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum944 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum944 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum944 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum944 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum944 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum945 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum945 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum945 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum945 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum945 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82362, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147414) =
      [(82360, 2), (82361, 2), (82362, 2)])

/-- Fully split scalar CSR row 147415, above 1054303. -/
theorem row_147415 : ordinaryPi (FullData.A.row (147415 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1054303) := ⟨Elkies28.K28Z034.datum948.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147415 : Fin 149155) 1054303
    Elkies28.K28Z034.datum948.translatedRoot Elkies28.K28Z034.datum949.translatedRoot Elkies28.K28Z034.datum950.translatedRoot
    Elkies28.K28Z034.datum948.exponent Elkies28.K28Z034.datum949.exponent Elkies28.K28Z034.datum950.exponent
    Elkies28.K28Z034.datum948.root Elkies28.K28Z034.datum949.root Elkies28.K28Z034.datum950.root
    82365 82366 82367
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum948 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum948 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum948 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum948 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum948 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum949 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum949 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum949 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum949 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum949 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82366, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum950 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum950 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum950 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum950 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum950 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82367, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147415) =
      [(82365, 2), (82366, 2), (82367, 2)])

/-- Fully split scalar CSR row 147416, above 1054321. -/
theorem row_147416 : ordinaryPi (FullData.A.row (147416 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1054321) := ⟨Elkies28.K28Z034.datum952.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147416 : Fin 149155) 1054321
    Elkies28.K28Z034.datum952.translatedRoot Elkies28.K28Z034.datum953.translatedRoot Elkies28.K28Z034.datum954.translatedRoot
    Elkies28.K28Z034.datum952.exponent Elkies28.K28Z034.datum953.exponent Elkies28.K28Z034.datum954.exponent
    Elkies28.K28Z034.datum952.root Elkies28.K28Z034.datum953.root Elkies28.K28Z034.datum954.root
    82369 82370 82371
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum952 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum952 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum952 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum953 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum953 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum953 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum954 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum954 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum954 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum954 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum954 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82371, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147416) =
      [(82369, 2), (82370, 2), (82371, 2)])

/-- Fully split scalar CSR row 147417, above 1054337. -/
theorem row_147417 : ordinaryPi (FullData.A.row (147417 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1054337) := ⟨Elkies28.K28Z034.datum955.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147417 : Fin 149155) 1054337
    Elkies28.K28Z034.datum955.translatedRoot Elkies28.K28Z034.datum956.translatedRoot Elkies28.K28Z034.datum957.translatedRoot
    Elkies28.K28Z034.datum955.exponent Elkies28.K28Z034.datum956.exponent Elkies28.K28Z034.datum957.exponent
    Elkies28.K28Z034.datum955.root Elkies28.K28Z034.datum956.root Elkies28.K28Z034.datum957.root
    82372 82373 82374
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum955 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum955 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum955 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum955 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum955 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum956 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum956 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum956 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum956 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum956 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum957 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum957 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum957 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum957 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum957 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82374, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147417) =
      [(82372, 2), (82373, 2), (82374, 2)])

/-- Fully split scalar CSR row 147418, above 1054423. -/
theorem row_147418 : ordinaryPi (FullData.A.row (147418 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1054423) := ⟨Elkies28.K28Z034.datum961.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147418 : Fin 149155) 1054423
    Elkies28.K28Z034.datum961.translatedRoot Elkies28.K28Z034.datum962.translatedRoot Elkies28.K28Z034.datum963.translatedRoot
    Elkies28.K28Z034.datum961.exponent Elkies28.K28Z034.datum962.exponent Elkies28.K28Z034.datum963.exponent
    Elkies28.K28Z034.datum961.root Elkies28.K28Z034.datum962.root Elkies28.K28Z034.datum963.root
    82378 82379 82380
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum961 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum961 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum961 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum962 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum962 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum962 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum963 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum963 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum963 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82380, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147418) =
      [(82378, 2), (82379, 2), (82380, 2)])

/-- Fully split scalar CSR row 147419, above 1054577. -/
theorem row_147419 : ordinaryPi (FullData.A.row (147419 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1054577) := ⟨Elkies28.K28Z034.datum970.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147419 : Fin 149155) 1054577
    Elkies28.K28Z034.datum970.translatedRoot Elkies28.K28Z034.datum971.translatedRoot Elkies28.K28Z034.datum972.translatedRoot
    Elkies28.K28Z034.datum970.exponent Elkies28.K28Z034.datum971.exponent Elkies28.K28Z034.datum972.exponent
    Elkies28.K28Z034.datum970.root Elkies28.K28Z034.datum971.root Elkies28.K28Z034.datum972.root
    82387 82388 82389
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum970 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum970 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum970 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum970 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum970 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82387, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum971 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum971 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum971 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum971 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum971 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82388, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum972 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum972 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum972 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum972 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum972 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82389, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147419) =
      [(82387, 2), (82388, 2), (82389, 2)])

/-- Fully split scalar CSR row 147420, above 1054621. -/
theorem row_147420 : ordinaryPi (FullData.A.row (147420 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1054621) := ⟨Elkies28.K28Z034.datum977.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147420 : Fin 149155) 1054621
    Elkies28.K28Z034.datum977.translatedRoot Elkies28.K28Z034.datum978.translatedRoot Elkies28.K28Z034.datum979.translatedRoot
    Elkies28.K28Z034.datum977.exponent Elkies28.K28Z034.datum978.exponent Elkies28.K28Z034.datum979.exponent
    Elkies28.K28Z034.datum977.root Elkies28.K28Z034.datum978.root Elkies28.K28Z034.datum979.root
    82394 82395 82396
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum977 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum977 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum977 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum978 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum978 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum978 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum979 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum979 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum979 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82396, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147420) =
      [(82394, 2), (82395, 2), (82396, 2)])

/-- Fully split scalar CSR row 147421, above 1054649. -/
theorem row_147421 : ordinaryPi (FullData.A.row (147421 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1054649) := ⟨Elkies28.K28Z034.datum981.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147421 : Fin 149155) 1054649
    Elkies28.K28Z034.datum981.translatedRoot Elkies28.K28Z034.datum982.translatedRoot Elkies28.K28Z034.datum983.translatedRoot
    Elkies28.K28Z034.datum981.exponent Elkies28.K28Z034.datum982.exponent Elkies28.K28Z034.datum983.exponent
    Elkies28.K28Z034.datum981.root Elkies28.K28Z034.datum982.root Elkies28.K28Z034.datum983.root
    82398 82399 82400
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum981 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum981 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum981 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum981 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum981 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum982 ∈ Elkies28.K28C411.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum982 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum982 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum982 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum982 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum983 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum983 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum983 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum983 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum983 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82400, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147421) =
      [(82398, 2), (82399, 2), (82400, 2)])

/-- Fully split scalar CSR row 147422, above 1054679. -/
theorem row_147422 : ordinaryPi (FullData.A.row (147422 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1054679) := ⟨Elkies28.K28Z034.datum985.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147422 : Fin 149155) 1054679
    Elkies28.K28Z034.datum985.translatedRoot Elkies28.K28Z034.datum986.translatedRoot Elkies28.K28Z034.datum987.translatedRoot
    Elkies28.K28Z034.datum985.exponent Elkies28.K28Z034.datum986.exponent Elkies28.K28Z034.datum987.exponent
    Elkies28.K28Z034.datum985.root Elkies28.K28Z034.datum986.root Elkies28.K28Z034.datum987.root
    82402 82403 82404
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum985 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum985 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum985 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum985 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum985 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum986 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum986 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum986 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum987 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum987 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum987 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82404, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147422) =
      [(82402, 2), (82403, 2), (82404, 2)])

/-- Fully split scalar CSR row 147423, above 1054721. -/
theorem row_147423 : ordinaryPi (FullData.A.row (147423 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1054721) := ⟨Elkies28.K28Z034.datum988.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147423 : Fin 149155) 1054721
    Elkies28.K28Z034.datum988.translatedRoot Elkies28.K28Z034.datum989.translatedRoot Elkies28.K28Z034.datum990.translatedRoot
    Elkies28.K28Z034.datum988.exponent Elkies28.K28Z034.datum989.exponent Elkies28.K28Z034.datum990.exponent
    Elkies28.K28Z034.datum988.root Elkies28.K28Z034.datum989.root Elkies28.K28Z034.datum990.root
    82405 82406 82407
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum988 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum988 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum988 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum988 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum988 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum989 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum989 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum989 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum989 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum989 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum990 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum990 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum990 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum990 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum990 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82407, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147423) =
      [(82405, 2), (82406, 2), (82407, 2)])

/-- Fully split scalar CSR row 147424, above 1054733. -/
theorem row_147424 : ordinaryPi (FullData.A.row (147424 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1054733) := ⟨Elkies28.K28Z034.datum992.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147424 : Fin 149155) 1054733
    Elkies28.K28Z034.datum992.translatedRoot Elkies28.K28Z034.datum993.translatedRoot Elkies28.K28Z034.datum994.translatedRoot
    Elkies28.K28Z034.datum992.exponent Elkies28.K28Z034.datum993.exponent Elkies28.K28Z034.datum994.exponent
    Elkies28.K28Z034.datum992.root Elkies28.K28Z034.datum993.root Elkies28.K28Z034.datum994.root
    82409 82410 82411
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum992 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum992 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum992 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum992 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum992 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum993 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum993 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum993 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum994 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum994 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum994 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z034.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82411, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147424) =
      [(82409, 2), (82410, 2), (82411, 2)])

/-- Fully split scalar CSR row 147425, above 1054957. -/
theorem row_147425 : ordinaryPi (FullData.A.row (147425 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1054957) := ⟨Elkies28.K28Z035.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147425 : Fin 149155) 1054957
    Elkies28.K28Z035.datum003.translatedRoot Elkies28.K28Z035.datum004.translatedRoot Elkies28.K28Z035.datum005.translatedRoot
    Elkies28.K28Z035.datum003.exponent Elkies28.K28Z035.datum004.exponent Elkies28.K28Z035.datum005.exponent
    Elkies28.K28Z035.datum003.root Elkies28.K28Z035.datum004.root Elkies28.K28Z035.datum005.root
    82420 82421 82422
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum003 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum003 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum003 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum004 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum004 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum004 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum005 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum005 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum005 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82422, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147425) =
      [(82420, 2), (82421, 2), (82422, 2)])

/-- Fully split scalar CSR row 147426, above 1055017. -/
theorem row_147426 : ordinaryPi (FullData.A.row (147426 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1055017) := ⟨Elkies28.K28Z035.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147426 : Fin 149155) 1055017
    Elkies28.K28Z035.datum007.translatedRoot Elkies28.K28Z035.datum008.translatedRoot Elkies28.K28Z035.datum009.translatedRoot
    Elkies28.K28Z035.datum007.exponent Elkies28.K28Z035.datum008.exponent Elkies28.K28Z035.datum009.exponent
    Elkies28.K28Z035.datum007.root Elkies28.K28Z035.datum008.root Elkies28.K28Z035.datum009.root
    82424 82425 82426
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum007 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum007 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum007 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum008 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum008 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum008 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum009 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum009 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum009 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82426, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147426) =
      [(82424, 2), (82425, 2), (82426, 2)])

/-- Fully split scalar CSR row 147427, above 1055039. -/
theorem row_147427 : ordinaryPi (FullData.A.row (147427 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1055039) := ⟨Elkies28.K28Z035.datum010.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147427 : Fin 149155) 1055039
    Elkies28.K28Z035.datum010.translatedRoot Elkies28.K28Z035.datum011.translatedRoot Elkies28.K28Z035.datum012.translatedRoot
    Elkies28.K28Z035.datum010.exponent Elkies28.K28Z035.datum011.exponent Elkies28.K28Z035.datum012.exponent
    Elkies28.K28Z035.datum010.root Elkies28.K28Z035.datum011.root Elkies28.K28Z035.datum012.root
    82427 82428 82429
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum010 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum010 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum010 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum011 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum011 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum011 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum012 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum012 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum012 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82429, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147427) =
      [(82427, 2), (82428, 2), (82429, 2)])

/-- Fully split scalar CSR row 147428, above 1055141. -/
theorem row_147428 : ordinaryPi (FullData.A.row (147428 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1055141) := ⟨Elkies28.K28Z035.datum017.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147428 : Fin 149155) 1055141
    Elkies28.K28Z035.datum017.translatedRoot Elkies28.K28Z035.datum018.translatedRoot Elkies28.K28Z035.datum019.translatedRoot
    Elkies28.K28Z035.datum017.exponent Elkies28.K28Z035.datum018.exponent Elkies28.K28Z035.datum019.exponent
    Elkies28.K28Z035.datum017.root Elkies28.K28Z035.datum018.root Elkies28.K28Z035.datum019.root
    82434 82435 82436
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum017 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum017 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum017 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82434, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum018 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum018 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum018 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum019 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum019 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum019 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82436, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147428) =
      [(82434, 2), (82435, 2), (82436, 2)])

/-- Fully split scalar CSR row 147429, above 1055267. -/
theorem row_147429 : ordinaryPi (FullData.A.row (147429 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1055267) := ⟨Elkies28.K28Z035.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147429 : Fin 149155) 1055267
    Elkies28.K28Z035.datum026.translatedRoot Elkies28.K28Z035.datum027.translatedRoot Elkies28.K28Z035.datum028.translatedRoot
    Elkies28.K28Z035.datum026.exponent Elkies28.K28Z035.datum027.exponent Elkies28.K28Z035.datum028.exponent
    Elkies28.K28Z035.datum026.root Elkies28.K28Z035.datum027.root Elkies28.K28Z035.datum028.root
    82443 82444 82445
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum026 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum026 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum026 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum027 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum027 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum027 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum028 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum028 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum028 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82445, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147429) =
      [(82443, 2), (82444, 2), (82445, 2)])

/-- Fully split scalar CSR row 147430, above 1055269. -/
theorem row_147430 : ordinaryPi (FullData.A.row (147430 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1055269) := ⟨Elkies28.K28Z035.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147430 : Fin 149155) 1055269
    Elkies28.K28Z035.datum029.translatedRoot Elkies28.K28Z035.datum030.translatedRoot Elkies28.K28Z035.datum031.translatedRoot
    Elkies28.K28Z035.datum029.exponent Elkies28.K28Z035.datum030.exponent Elkies28.K28Z035.datum031.exponent
    Elkies28.K28Z035.datum029.root Elkies28.K28Z035.datum030.root Elkies28.K28Z035.datum031.root
    82446 82447 82448
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum029 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum029 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum029 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum030 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum030 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum030 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum031 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum031 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum031 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82448, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147430) =
      [(82446, 2), (82447, 2), (82448, 2)])

/-- Fully split scalar CSR row 147431, above 1055321. -/
theorem row_147431 : ordinaryPi (FullData.A.row (147431 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1055321) := ⟨Elkies28.K28Z035.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147431 : Fin 149155) 1055321
    Elkies28.K28Z035.datum032.translatedRoot Elkies28.K28Z035.datum033.translatedRoot Elkies28.K28Z035.datum034.translatedRoot
    Elkies28.K28Z035.datum032.exponent Elkies28.K28Z035.datum033.exponent Elkies28.K28Z035.datum034.exponent
    Elkies28.K28Z035.datum032.root Elkies28.K28Z035.datum033.root Elkies28.K28Z035.datum034.root
    82449 82450 82451
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum032 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum032 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum032 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum033 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum033 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum033 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum034 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum034 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum034 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82451, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147431) =
      [(82449, 2), (82450, 2), (82451, 2)])

/-- Fully split scalar CSR row 147432, above 1055399. -/
theorem row_147432 : ordinaryPi (FullData.A.row (147432 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1055399) := ⟨Elkies28.K28Z035.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147432 : Fin 149155) 1055399
    Elkies28.K28Z035.datum037.translatedRoot Elkies28.K28Z035.datum038.translatedRoot Elkies28.K28Z035.datum039.translatedRoot
    Elkies28.K28Z035.datum037.exponent Elkies28.K28Z035.datum038.exponent Elkies28.K28Z035.datum039.exponent
    Elkies28.K28Z035.datum037.root Elkies28.K28Z035.datum038.root Elkies28.K28Z035.datum039.root
    82454 82455 82456
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum037 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum037 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum037 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum038 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum038 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum038 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum039 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum039 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum039 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82456, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147432) =
      [(82454, 2), (82455, 2), (82456, 2)])

/-- Fully split scalar CSR row 147433, above 1055531. -/
theorem row_147433 : ordinaryPi (FullData.A.row (147433 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1055531) := ⟨Elkies28.K28Z035.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147433 : Fin 149155) 1055531
    Elkies28.K28Z035.datum043.translatedRoot Elkies28.K28Z035.datum044.translatedRoot Elkies28.K28Z035.datum045.translatedRoot
    Elkies28.K28Z035.datum043.exponent Elkies28.K28Z035.datum044.exponent Elkies28.K28Z035.datum045.exponent
    Elkies28.K28Z035.datum043.root Elkies28.K28Z035.datum044.root Elkies28.K28Z035.datum045.root
    82460 82461 82462
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum043 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum043 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum043 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum044 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum044 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum044 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum045 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum045 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum045 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82462, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147433) =
      [(82460, 2), (82461, 2), (82462, 2)])

/-- Fully split scalar CSR row 147434, above 1055603. -/
theorem row_147434 : ordinaryPi (FullData.A.row (147434 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1055603) := ⟨Elkies28.K28Z035.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147434 : Fin 149155) 1055603
    Elkies28.K28Z035.datum049.translatedRoot Elkies28.K28Z035.datum050.translatedRoot Elkies28.K28Z035.datum051.translatedRoot
    Elkies28.K28Z035.datum049.exponent Elkies28.K28Z035.datum050.exponent Elkies28.K28Z035.datum051.exponent
    Elkies28.K28Z035.datum049.root Elkies28.K28Z035.datum050.root Elkies28.K28Z035.datum051.root
    82466 82467 82468
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum049 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum049 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum049 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum050 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum050 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum050 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum051 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum051 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum051 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82468, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147434) =
      [(82466, 2), (82467, 2), (82468, 2)])

/-- Fully split scalar CSR row 147435, above 1055741. -/
theorem row_147435 : ordinaryPi (FullData.A.row (147435 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1055741) := ⟨Elkies28.K28Z035.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147435 : Fin 149155) 1055741
    Elkies28.K28Z035.datum056.translatedRoot Elkies28.K28Z035.datum057.translatedRoot Elkies28.K28Z035.datum058.translatedRoot
    Elkies28.K28Z035.datum056.exponent Elkies28.K28Z035.datum057.exponent Elkies28.K28Z035.datum058.exponent
    Elkies28.K28Z035.datum056.root Elkies28.K28Z035.datum057.root Elkies28.K28Z035.datum058.root
    82473 82474 82475
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum056 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum056 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum056 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum057 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum057 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum057 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum058 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum058 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum058 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82475, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147435) =
      [(82473, 2), (82474, 2), (82475, 2)])

/-- Fully split scalar CSR row 147436, above 1055801. -/
theorem row_147436 : ordinaryPi (FullData.A.row (147436 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1055801) := ⟨Elkies28.K28Z035.datum060.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147436 : Fin 149155) 1055801
    Elkies28.K28Z035.datum060.translatedRoot Elkies28.K28Z035.datum061.translatedRoot Elkies28.K28Z035.datum062.translatedRoot
    Elkies28.K28Z035.datum060.exponent Elkies28.K28Z035.datum061.exponent Elkies28.K28Z035.datum062.exponent
    Elkies28.K28Z035.datum060.root Elkies28.K28Z035.datum061.root Elkies28.K28Z035.datum062.root
    82477 82478 82479
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum060 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum060 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum060 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82477, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum061 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum061 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum061 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum062 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum062 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum062 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82479, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147436) =
      [(82477, 2), (82478, 2), (82479, 2)])

/-- Fully split scalar CSR row 147437, above 1055809. -/
theorem row_147437 : ordinaryPi (FullData.A.row (147437 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1055809) := ⟨Elkies28.K28Z035.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147437 : Fin 149155) 1055809
    Elkies28.K28Z035.datum063.translatedRoot Elkies28.K28Z035.datum064.translatedRoot Elkies28.K28Z035.datum065.translatedRoot
    Elkies28.K28Z035.datum063.exponent Elkies28.K28Z035.datum064.exponent Elkies28.K28Z035.datum065.exponent
    Elkies28.K28Z035.datum063.root Elkies28.K28Z035.datum064.root Elkies28.K28Z035.datum065.root
    82480 82481 82482
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum063 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum063 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum063 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82480, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum064 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum064 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum064 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum065 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum065 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum065 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82482, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147437) =
      [(82480, 2), (82481, 2), (82482, 2)])

/-- Fully split scalar CSR row 147438, above 1055839. -/
theorem row_147438 : ordinaryPi (FullData.A.row (147438 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1055839) := ⟨Elkies28.K28Z035.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147438 : Fin 149155) 1055839
    Elkies28.K28Z035.datum067.translatedRoot Elkies28.K28Z035.datum068.translatedRoot Elkies28.K28Z035.datum069.translatedRoot
    Elkies28.K28Z035.datum067.exponent Elkies28.K28Z035.datum068.exponent Elkies28.K28Z035.datum069.exponent
    Elkies28.K28Z035.datum067.root Elkies28.K28Z035.datum068.root Elkies28.K28Z035.datum069.root
    82484 82485 82486
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum067 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum067 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum067 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum068 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum068 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum068 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum069 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum069 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum069 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82486, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147438) =
      [(82484, 2), (82485, 2), (82486, 2)])

/-- Fully split scalar CSR row 147439, above 1055851. -/
theorem row_147439 : ordinaryPi (FullData.A.row (147439 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1055851) := ⟨Elkies28.K28Z035.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147439 : Fin 149155) 1055851
    Elkies28.K28Z035.datum070.translatedRoot Elkies28.K28Z035.datum071.translatedRoot Elkies28.K28Z035.datum072.translatedRoot
    Elkies28.K28Z035.datum070.exponent Elkies28.K28Z035.datum071.exponent Elkies28.K28Z035.datum072.exponent
    Elkies28.K28Z035.datum070.root Elkies28.K28Z035.datum071.root Elkies28.K28Z035.datum072.root
    82487 82488 82489
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum070 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum070 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum070 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum071 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum071 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum071 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum072 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum072 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum072 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82489, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147439) =
      [(82487, 2), (82488, 2), (82489, 2)])

/-- Fully split scalar CSR row 147440, above 1055897. -/
theorem row_147440 : ordinaryPi (FullData.A.row (147440 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1055897) := ⟨Elkies28.K28Z035.datum077.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147440 : Fin 149155) 1055897
    Elkies28.K28Z035.datum077.translatedRoot Elkies28.K28Z035.datum078.translatedRoot Elkies28.K28Z035.datum079.translatedRoot
    Elkies28.K28Z035.datum077.exponent Elkies28.K28Z035.datum078.exponent Elkies28.K28Z035.datum079.exponent
    Elkies28.K28Z035.datum077.root Elkies28.K28Z035.datum078.root Elkies28.K28Z035.datum079.root
    82494 82495 82496
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum077 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum077 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum077 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum078 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum078 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum078 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum079 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum079 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum079 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82496, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147440) =
      [(82494, 2), (82495, 2), (82496, 2)])

/-- Fully split scalar CSR row 147441, above 1055917. -/
theorem row_147441 : ordinaryPi (FullData.A.row (147441 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1055917) := ⟨Elkies28.K28Z035.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147441 : Fin 149155) 1055917
    Elkies28.K28Z035.datum080.translatedRoot Elkies28.K28Z035.datum081.translatedRoot Elkies28.K28Z035.datum082.translatedRoot
    Elkies28.K28Z035.datum080.exponent Elkies28.K28Z035.datum081.exponent Elkies28.K28Z035.datum082.exponent
    Elkies28.K28Z035.datum080.root Elkies28.K28Z035.datum081.root Elkies28.K28Z035.datum082.root
    82497 82498 82499
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum080 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum080 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum080 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82497, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum081 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum081 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum081 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum082 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum082 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum082 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82499, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147441) =
      [(82497, 2), (82498, 2), (82499, 2)])

/-- Fully split scalar CSR row 147442, above 1055959. -/
theorem row_147442 : ordinaryPi (FullData.A.row (147442 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1055959) := ⟨Elkies28.K28Z035.datum086.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147442 : Fin 149155) 1055959
    Elkies28.K28Z035.datum086.translatedRoot Elkies28.K28Z035.datum087.translatedRoot Elkies28.K28Z035.datum088.translatedRoot
    Elkies28.K28Z035.datum086.exponent Elkies28.K28Z035.datum087.exponent Elkies28.K28Z035.datum088.exponent
    Elkies28.K28Z035.datum086.root Elkies28.K28Z035.datum087.root Elkies28.K28Z035.datum088.root
    82503 82504 82505
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum086 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum086 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum086 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum087 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum087 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum087 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum088 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum088 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum088 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82505, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147442) =
      [(82503, 2), (82504, 2), (82505, 2)])

/-- Fully split scalar CSR row 147443, above 1056071. -/
theorem row_147443 : ordinaryPi (FullData.A.row (147443 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1056071) := ⟨Elkies28.K28Z035.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147443 : Fin 149155) 1056071
    Elkies28.K28Z035.datum095.translatedRoot Elkies28.K28Z035.datum096.translatedRoot Elkies28.K28Z035.datum097.translatedRoot
    Elkies28.K28Z035.datum095.exponent Elkies28.K28Z035.datum096.exponent Elkies28.K28Z035.datum097.exponent
    Elkies28.K28Z035.datum095.root Elkies28.K28Z035.datum096.root Elkies28.K28Z035.datum097.root
    82512 82513 82514
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum095 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum095 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum095 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum096 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum096 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum096 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum097 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum097 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum097 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82514, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147443) =
      [(82512, 2), (82513, 2), (82514, 2)])

/-- Fully split scalar CSR row 147444, above 1056161. -/
theorem row_147444 : ordinaryPi (FullData.A.row (147444 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1056161) := ⟨Elkies28.K28Z035.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147444 : Fin 149155) 1056161
    Elkies28.K28Z035.datum101.translatedRoot Elkies28.K28Z035.datum102.translatedRoot Elkies28.K28Z035.datum103.translatedRoot
    Elkies28.K28Z035.datum101.exponent Elkies28.K28Z035.datum102.exponent Elkies28.K28Z035.datum103.exponent
    Elkies28.K28Z035.datum101.root Elkies28.K28Z035.datum102.root Elkies28.K28Z035.datum103.root
    82518 82519 82520
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum101 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum101 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum101 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum102 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum102 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum102 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82519, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum103 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum103 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum103 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82520, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147444) =
      [(82518, 2), (82519, 2), (82520, 2)])

/-- Fully split scalar CSR row 147445, above 1056179. -/
theorem row_147445 : ordinaryPi (FullData.A.row (147445 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1056179) := ⟨Elkies28.K28Z035.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147445 : Fin 149155) 1056179
    Elkies28.K28Z035.datum105.translatedRoot Elkies28.K28Z035.datum106.translatedRoot Elkies28.K28Z035.datum107.translatedRoot
    Elkies28.K28Z035.datum105.exponent Elkies28.K28Z035.datum106.exponent Elkies28.K28Z035.datum107.exponent
    Elkies28.K28Z035.datum105.root Elkies28.K28Z035.datum106.root Elkies28.K28Z035.datum107.root
    82522 82523 82524
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum105 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum105 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum105 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum106 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum106 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum106 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum107 ∈ Elkies28.K28C412.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum107 ∈ Elkies28.K28T00N051.rawData := by
        rw [Elkies28.K28T00N051.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum107 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z035.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨82524, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147445) =
      [(82522, 2), (82523, 2), (82524, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
