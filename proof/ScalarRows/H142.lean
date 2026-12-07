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
/-- Fully split scalar CSR row 147846, above 1089421. -/
theorem row_147846 : ordinaryPi (FullData.A.row (147846 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1089421) := ⟨Elkies28.K28Z037.datum491.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147846 : Fin 149155) 1089421
    Elkies28.K28Z037.datum491.translatedRoot Elkies28.K28Z037.datum492.translatedRoot Elkies28.K28Z037.datum493.translatedRoot
    Elkies28.K28Z037.datum491.exponent Elkies28.K28Z037.datum492.exponent Elkies28.K28Z037.datum493.exponent
    Elkies28.K28Z037.datum491.root Elkies28.K28Z037.datum492.root Elkies28.K28Z037.datum493.root
    84908 84909 84910
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum491 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum491 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum491 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum491 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum491 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum492 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum492 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum492 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum492 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum492 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum493 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum493 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum493 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum493 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum493 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84910, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147846) =
      [(84908, 2), (84909, 2), (84910, 2)])

/-- Fully split scalar CSR row 147847, above 1089481. -/
theorem row_147847 : ordinaryPi (FullData.A.row (147847 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1089481) := ⟨Elkies28.K28Z037.datum498.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147847 : Fin 149155) 1089481
    Elkies28.K28Z037.datum498.translatedRoot Elkies28.K28Z037.datum499.translatedRoot Elkies28.K28Z037.datum500.translatedRoot
    Elkies28.K28Z037.datum498.exponent Elkies28.K28Z037.datum499.exponent Elkies28.K28Z037.datum500.exponent
    Elkies28.K28Z037.datum498.root Elkies28.K28Z037.datum499.root Elkies28.K28Z037.datum500.root
    84915 84916 84917
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum498 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum498 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum498 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum498 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum498 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum499 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum499 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum499 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum499 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum499 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum500 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum500 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum500 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum500 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum500 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84917, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147847) =
      [(84915, 2), (84916, 2), (84917, 2)])

/-- Fully split scalar CSR row 147848, above 1089523. -/
theorem row_147848 : ordinaryPi (FullData.A.row (147848 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1089523) := ⟨Elkies28.K28Z037.datum504.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147848 : Fin 149155) 1089523
    Elkies28.K28Z037.datum504.translatedRoot Elkies28.K28Z037.datum505.translatedRoot Elkies28.K28Z037.datum506.translatedRoot
    Elkies28.K28Z037.datum504.exponent Elkies28.K28Z037.datum505.exponent Elkies28.K28Z037.datum506.exponent
    Elkies28.K28Z037.datum504.root Elkies28.K28Z037.datum505.root Elkies28.K28Z037.datum506.root
    84921 84922 84923
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum504 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum504 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum504 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum504 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum504 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum505 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum505 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum505 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum505 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum505 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum506 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum506 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum506 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum506 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum506 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84923, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147848) =
      [(84921, 2), (84922, 2), (84923, 2)])

/-- Fully split scalar CSR row 147849, above 1089551. -/
theorem row_147849 : ordinaryPi (FullData.A.row (147849 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1089551) := ⟨Elkies28.K28Z037.datum507.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147849 : Fin 149155) 1089551
    Elkies28.K28Z037.datum507.translatedRoot Elkies28.K28Z037.datum508.translatedRoot Elkies28.K28Z037.datum509.translatedRoot
    Elkies28.K28Z037.datum507.exponent Elkies28.K28Z037.datum508.exponent Elkies28.K28Z037.datum509.exponent
    Elkies28.K28Z037.datum507.root Elkies28.K28Z037.datum508.root Elkies28.K28Z037.datum509.root
    84924 84925 84926
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum507 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum507 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum507 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum507 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum507 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum508 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum508 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum508 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum508 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum508 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum509 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum509 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum509 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum509 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum509 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84926, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147849) =
      [(84924, 2), (84925, 2), (84926, 2)])

/-- Fully split scalar CSR row 147850, above 1089563. -/
theorem row_147850 : ordinaryPi (FullData.A.row (147850 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1089563) := ⟨Elkies28.K28Z037.datum510.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147850 : Fin 149155) 1089563
    Elkies28.K28Z037.datum510.translatedRoot Elkies28.K28Z037.datum511.translatedRoot Elkies28.K28Z037.datum512.translatedRoot
    Elkies28.K28Z037.datum510.exponent Elkies28.K28Z037.datum511.exponent Elkies28.K28Z037.datum512.exponent
    Elkies28.K28Z037.datum510.root Elkies28.K28Z037.datum511.root Elkies28.K28Z037.datum512.root
    84927 84928 84929
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum510 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum510 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum510 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum510 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum510 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum511 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum511 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum511 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum511 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum511 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84928, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum512 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum512 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum512 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum512 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum512 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84929, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147850) =
      [(84927, 2), (84928, 2), (84929, 2)])

/-- Fully split scalar CSR row 147851, above 1089653. -/
theorem row_147851 : ordinaryPi (FullData.A.row (147851 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1089653) := ⟨Elkies28.K28Z037.datum514.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147851 : Fin 149155) 1089653
    Elkies28.K28Z037.datum514.translatedRoot Elkies28.K28Z037.datum515.translatedRoot Elkies28.K28Z037.datum516.translatedRoot
    Elkies28.K28Z037.datum514.exponent Elkies28.K28Z037.datum515.exponent Elkies28.K28Z037.datum516.exponent
    Elkies28.K28Z037.datum514.root Elkies28.K28Z037.datum515.root Elkies28.K28Z037.datum516.root
    84931 84932 84933
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum514 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum514 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum514 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum514 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum514 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum515 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum515 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum515 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum515 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum515 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84932, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum516 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum516 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum516 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum516 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum516 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84933, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147851) =
      [(84931, 2), (84932, 2), (84933, 2)])

/-- Fully split scalar CSR row 147852, above 1089661. -/
theorem row_147852 : ordinaryPi (FullData.A.row (147852 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1089661) := ⟨Elkies28.K28Z037.datum517.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147852 : Fin 149155) 1089661
    Elkies28.K28Z037.datum517.translatedRoot Elkies28.K28Z037.datum518.translatedRoot Elkies28.K28Z037.datum519.translatedRoot
    Elkies28.K28Z037.datum517.exponent Elkies28.K28Z037.datum518.exponent Elkies28.K28Z037.datum519.exponent
    Elkies28.K28Z037.datum517.root Elkies28.K28Z037.datum518.root Elkies28.K28Z037.datum519.root
    84934 84935 84936
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum517 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum517 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum517 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum517 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum517 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum518 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum518 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum518 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum518 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum518 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum519 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum519 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum519 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum519 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum519 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84936, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147852) =
      [(84934, 2), (84935, 2), (84936, 2)])

/-- Fully split scalar CSR row 147853, above 1090097. -/
theorem row_147853 : ordinaryPi (FullData.A.row (147853 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1090097) := ⟨Elkies28.K28Z037.datum536.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147853 : Fin 149155) 1090097
    Elkies28.K28Z037.datum536.translatedRoot Elkies28.K28Z037.datum537.translatedRoot Elkies28.K28Z037.datum538.translatedRoot
    Elkies28.K28Z037.datum536.exponent Elkies28.K28Z037.datum537.exponent Elkies28.K28Z037.datum538.exponent
    Elkies28.K28Z037.datum536.root Elkies28.K28Z037.datum537.root Elkies28.K28Z037.datum538.root
    84953 84954 84955
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum536 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum536 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum536 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum536 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum536 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84953, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum537 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum537 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum537 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum537 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum537 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum538 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum538 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum538 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum538 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum538 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84955, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147853) =
      [(84953, 2), (84954, 2), (84955, 2)])

/-- Fully split scalar CSR row 147854, above 1090181. -/
theorem row_147854 : ordinaryPi (FullData.A.row (147854 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1090181) := ⟨Elkies28.K28Z037.datum542.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147854 : Fin 149155) 1090181
    Elkies28.K28Z037.datum542.translatedRoot Elkies28.K28Z037.datum543.translatedRoot Elkies28.K28Z037.datum544.translatedRoot
    Elkies28.K28Z037.datum542.exponent Elkies28.K28Z037.datum543.exponent Elkies28.K28Z037.datum544.exponent
    Elkies28.K28Z037.datum542.root Elkies28.K28Z037.datum543.root Elkies28.K28Z037.datum544.root
    84959 84960 84961
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum542 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum542 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum542 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum542 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum542 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum543 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum543 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum543 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum543 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum543 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum544 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum544 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum544 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum544 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum544 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84961, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147854) =
      [(84959, 2), (84960, 2), (84961, 2)])

/-- Fully split scalar CSR row 147855, above 1090241. -/
theorem row_147855 : ordinaryPi (FullData.A.row (147855 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1090241) := ⟨Elkies28.K28Z037.datum548.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147855 : Fin 149155) 1090241
    Elkies28.K28Z037.datum548.translatedRoot Elkies28.K28Z037.datum549.translatedRoot Elkies28.K28Z037.datum550.translatedRoot
    Elkies28.K28Z037.datum548.exponent Elkies28.K28Z037.datum549.exponent Elkies28.K28Z037.datum550.exponent
    Elkies28.K28Z037.datum548.root Elkies28.K28Z037.datum549.root Elkies28.K28Z037.datum550.root
    84965 84966 84967
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum548 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum548 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum548 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum548 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum548 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum549 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum549 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum549 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum549 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum549 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum550 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum550 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum550 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum550 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum550 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84967, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147855) =
      [(84965, 2), (84966, 2), (84967, 2)])

/-- Fully split scalar CSR row 147856, above 1090249. -/
theorem row_147856 : ordinaryPi (FullData.A.row (147856 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1090249) := ⟨Elkies28.K28Z037.datum551.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147856 : Fin 149155) 1090249
    Elkies28.K28Z037.datum551.translatedRoot Elkies28.K28Z037.datum552.translatedRoot Elkies28.K28Z037.datum553.translatedRoot
    Elkies28.K28Z037.datum551.exponent Elkies28.K28Z037.datum552.exponent Elkies28.K28Z037.datum553.exponent
    Elkies28.K28Z037.datum551.root Elkies28.K28Z037.datum552.root Elkies28.K28Z037.datum553.root
    84968 84969 84970
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum551 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum551 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum551 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum551 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum551 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum552 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum552 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum552 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum552 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum552 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum553 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum553 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum553 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum553 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum553 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84970, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147856) =
      [(84968, 2), (84969, 2), (84970, 2)])

/-- Fully split scalar CSR row 147857, above 1090423. -/
theorem row_147857 : ordinaryPi (FullData.A.row (147857 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1090423) := ⟨Elkies28.K28Z037.datum561.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147857 : Fin 149155) 1090423
    Elkies28.K28Z037.datum561.translatedRoot Elkies28.K28Z037.datum562.translatedRoot Elkies28.K28Z037.datum563.translatedRoot
    Elkies28.K28Z037.datum561.exponent Elkies28.K28Z037.datum562.exponent Elkies28.K28Z037.datum563.exponent
    Elkies28.K28Z037.datum561.root Elkies28.K28Z037.datum562.root Elkies28.K28Z037.datum563.root
    84978 84979 84980
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum561 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum561 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum561 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum561 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum561 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum562 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum562 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum562 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum562 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum562 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum563 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum563 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum563 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum563 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum563 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84980, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147857) =
      [(84978, 2), (84979, 2), (84980, 2)])

/-- Fully split scalar CSR row 147858, above 1090577. -/
theorem row_147858 : ordinaryPi (FullData.A.row (147858 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1090577) := ⟨Elkies28.K28Z037.datum570.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147858 : Fin 149155) 1090577
    Elkies28.K28Z037.datum570.translatedRoot Elkies28.K28Z037.datum571.translatedRoot Elkies28.K28Z037.datum572.translatedRoot
    Elkies28.K28Z037.datum570.exponent Elkies28.K28Z037.datum571.exponent Elkies28.K28Z037.datum572.exponent
    Elkies28.K28Z037.datum570.root Elkies28.K28Z037.datum571.root Elkies28.K28Z037.datum572.root
    84987 84988 84989
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum570 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum570 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum570 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum570 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum570 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum571 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum571 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum571 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum571 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum571 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum572 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum572 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum572 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum572 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum572 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84989, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147858) =
      [(84987, 2), (84988, 2), (84989, 2)])

/-- Fully split scalar CSR row 147859, above 1090589. -/
theorem row_147859 : ordinaryPi (FullData.A.row (147859 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1090589) := ⟨Elkies28.K28Z037.datum573.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147859 : Fin 149155) 1090589
    Elkies28.K28Z037.datum573.translatedRoot Elkies28.K28Z037.datum574.translatedRoot Elkies28.K28Z037.datum575.translatedRoot
    Elkies28.K28Z037.datum573.exponent Elkies28.K28Z037.datum574.exponent Elkies28.K28Z037.datum575.exponent
    Elkies28.K28Z037.datum573.root Elkies28.K28Z037.datum574.root Elkies28.K28Z037.datum575.root
    84990 84991 84992
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum573 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum573 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum573 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum573 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum573 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84990, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum574 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum574 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum574 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum574 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum574 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum575 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum575 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum575 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum575 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum575 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84992, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147859) =
      [(84990, 2), (84991, 2), (84992, 2)])

/-- Fully split scalar CSR row 147860, above 1090597. -/
theorem row_147860 : ordinaryPi (FullData.A.row (147860 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1090597) := ⟨Elkies28.K28Z037.datum576.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147860 : Fin 149155) 1090597
    Elkies28.K28Z037.datum576.translatedRoot Elkies28.K28Z037.datum577.translatedRoot Elkies28.K28Z037.datum578.translatedRoot
    Elkies28.K28Z037.datum576.exponent Elkies28.K28Z037.datum577.exponent Elkies28.K28Z037.datum578.exponent
    Elkies28.K28Z037.datum576.root Elkies28.K28Z037.datum577.root Elkies28.K28Z037.datum578.root
    84993 84994 84995
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum576 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum576 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum576 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum576 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum576 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum577 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum577 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum577 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum577 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum577 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum578 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum578 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum578 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum578 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum578 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84995, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147860) =
      [(84993, 2), (84994, 2), (84995, 2)])

/-- Fully split scalar CSR row 147861, above 1090711. -/
theorem row_147861 : ordinaryPi (FullData.A.row (147861 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1090711) := ⟨Elkies28.K28Z037.datum582.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147861 : Fin 149155) 1090711
    Elkies28.K28Z037.datum582.translatedRoot Elkies28.K28Z037.datum583.translatedRoot Elkies28.K28Z037.datum584.translatedRoot
    Elkies28.K28Z037.datum582.exponent Elkies28.K28Z037.datum583.exponent Elkies28.K28Z037.datum584.exponent
    Elkies28.K28Z037.datum582.root Elkies28.K28Z037.datum583.root Elkies28.K28Z037.datum584.root
    84999 85000 85001
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum582 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum582 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum582 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum582 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum582 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum583 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum583 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum583 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum583 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum583 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum584 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum584 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum584 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum584 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum584 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85001, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147861) =
      [(84999, 2), (85000, 2), (85001, 2)])

/-- Fully split scalar CSR row 147862, above 1090759. -/
theorem row_147862 : ordinaryPi (FullData.A.row (147862 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1090759) := ⟨Elkies28.K28Z037.datum587.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147862 : Fin 149155) 1090759
    Elkies28.K28Z037.datum587.translatedRoot Elkies28.K28Z037.datum588.translatedRoot Elkies28.K28Z037.datum589.translatedRoot
    Elkies28.K28Z037.datum587.exponent Elkies28.K28Z037.datum588.exponent Elkies28.K28Z037.datum589.exponent
    Elkies28.K28Z037.datum587.root Elkies28.K28Z037.datum588.root Elkies28.K28Z037.datum589.root
    85004 85005 85006
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum587 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum587 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum587 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum587 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum587 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum588 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum588 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum588 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum588 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum588 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum589 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum589 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum589 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum589 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum589 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85006, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147862) =
      [(85004, 2), (85005, 2), (85006, 2)])

/-- Fully split scalar CSR row 147863, above 1090891. -/
theorem row_147863 : ordinaryPi (FullData.A.row (147863 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1090891) := ⟨Elkies28.K28Z037.datum597.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147863 : Fin 149155) 1090891
    Elkies28.K28Z037.datum597.translatedRoot Elkies28.K28Z037.datum598.translatedRoot Elkies28.K28Z037.datum599.translatedRoot
    Elkies28.K28Z037.datum597.exponent Elkies28.K28Z037.datum598.exponent Elkies28.K28Z037.datum599.exponent
    Elkies28.K28Z037.datum597.root Elkies28.K28Z037.datum598.root Elkies28.K28Z037.datum599.root
    85014 85015 85016
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum597 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum597 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum597 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum597 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum597 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum598 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum598 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum598 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum598 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum598 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85015, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum599 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum599 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum599 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum599 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum599 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85016, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147863) =
      [(85014, 2), (85015, 2), (85016, 2)])

/-- Fully split scalar CSR row 147864, above 1090919. -/
theorem row_147864 : ordinaryPi (FullData.A.row (147864 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1090919) := ⟨Elkies28.K28Z037.datum602.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147864 : Fin 149155) 1090919
    Elkies28.K28Z037.datum602.translatedRoot Elkies28.K28Z037.datum603.translatedRoot Elkies28.K28Z037.datum604.translatedRoot
    Elkies28.K28Z037.datum602.exponent Elkies28.K28Z037.datum603.exponent Elkies28.K28Z037.datum604.exponent
    Elkies28.K28Z037.datum602.root Elkies28.K28Z037.datum603.root Elkies28.K28Z037.datum604.root
    85019 85020 85021
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum602 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum602 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum602 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum602 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum602 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum603 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum603 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum603 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum603 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum603 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum604 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum604 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum604 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum604 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum604 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85021, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147864) =
      [(85019, 2), (85020, 2), (85021, 2)])

/-- Fully split scalar CSR row 147865, above 1090997. -/
theorem row_147865 : ordinaryPi (FullData.A.row (147865 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1090997) := ⟨Elkies28.K28Z037.datum611.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147865 : Fin 149155) 1090997
    Elkies28.K28Z037.datum611.translatedRoot Elkies28.K28Z037.datum612.translatedRoot Elkies28.K28Z037.datum613.translatedRoot
    Elkies28.K28Z037.datum611.exponent Elkies28.K28Z037.datum612.exponent Elkies28.K28Z037.datum613.exponent
    Elkies28.K28Z037.datum611.root Elkies28.K28Z037.datum612.root Elkies28.K28Z037.datum613.root
    85028 85029 85030
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum611 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum611 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum611 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum611 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum611 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum612 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum612 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum612 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum612 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum612 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85029, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum613 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum613 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum613 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum613 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum613 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85030, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147865) =
      [(85028, 2), (85029, 2), (85030, 2)])

/-- Fully split scalar CSR row 147866, above 1091021. -/
theorem row_147866 : ordinaryPi (FullData.A.row (147866 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1091021) := ⟨Elkies28.K28Z037.datum614.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147866 : Fin 149155) 1091021
    Elkies28.K28Z037.datum614.translatedRoot Elkies28.K28Z037.datum615.translatedRoot Elkies28.K28Z037.datum616.translatedRoot
    Elkies28.K28Z037.datum614.exponent Elkies28.K28Z037.datum615.exponent Elkies28.K28Z037.datum616.exponent
    Elkies28.K28Z037.datum614.root Elkies28.K28Z037.datum615.root Elkies28.K28Z037.datum616.root
    85031 85032 85033
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum614 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum614 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum614 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum614 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum614 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum615 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum615 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum615 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum615 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum615 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum616 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum616 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum616 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum616 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum616 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85033, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147866) =
      [(85031, 2), (85032, 2), (85033, 2)])

/-- Fully split scalar CSR row 147867, above 1091063. -/
theorem row_147867 : ordinaryPi (FullData.A.row (147867 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1091063) := ⟨Elkies28.K28Z037.datum620.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147867 : Fin 149155) 1091063
    Elkies28.K28Z037.datum620.translatedRoot Elkies28.K28Z037.datum621.translatedRoot Elkies28.K28Z037.datum622.translatedRoot
    Elkies28.K28Z037.datum620.exponent Elkies28.K28Z037.datum621.exponent Elkies28.K28Z037.datum622.exponent
    Elkies28.K28Z037.datum620.root Elkies28.K28Z037.datum621.root Elkies28.K28Z037.datum622.root
    85037 85038 85039
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum620 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum620 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum620 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum620 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum620 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum621 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum621 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum621 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum622 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum622 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum622 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85039, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147867) =
      [(85037, 2), (85038, 2), (85039, 2)])

/-- Fully split scalar CSR row 147868, above 1091329. -/
theorem row_147868 : ordinaryPi (FullData.A.row (147868 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1091329) := ⟨Elkies28.K28Z037.datum635.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147868 : Fin 149155) 1091329
    Elkies28.K28Z037.datum635.translatedRoot Elkies28.K28Z037.datum636.translatedRoot Elkies28.K28Z037.datum637.translatedRoot
    Elkies28.K28Z037.datum635.exponent Elkies28.K28Z037.datum636.exponent Elkies28.K28Z037.datum637.exponent
    Elkies28.K28Z037.datum635.root Elkies28.K28Z037.datum636.root Elkies28.K28Z037.datum637.root
    85052 85053 85054
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum635 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum635 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum635 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum636 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum636 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum636 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum636 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum636 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum637 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum637 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum637 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum637 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum637 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85054, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147868) =
      [(85052, 2), (85053, 2), (85054, 2)])

/-- Fully split scalar CSR row 147869, above 1091399. -/
theorem row_147869 : ordinaryPi (FullData.A.row (147869 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1091399) := ⟨Elkies28.K28Z037.datum640.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147869 : Fin 149155) 1091399
    Elkies28.K28Z037.datum640.translatedRoot Elkies28.K28Z037.datum641.translatedRoot Elkies28.K28Z037.datum642.translatedRoot
    Elkies28.K28Z037.datum640.exponent Elkies28.K28Z037.datum641.exponent Elkies28.K28Z037.datum642.exponent
    Elkies28.K28Z037.datum640.root Elkies28.K28Z037.datum641.root Elkies28.K28Z037.datum642.root
    85057 85058 85059
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum640 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum640 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum640 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum640 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum640 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum641 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum641 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum641 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum641 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum641 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum642 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum642 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum642 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum642 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum642 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85059, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147869) =
      [(85057, 2), (85058, 2), (85059, 2)])

/-- Fully split scalar CSR row 147870, above 1091459. -/
theorem row_147870 : ordinaryPi (FullData.A.row (147870 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1091459) := ⟨Elkies28.K28Z037.datum643.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147870 : Fin 149155) 1091459
    Elkies28.K28Z037.datum643.translatedRoot Elkies28.K28Z037.datum644.translatedRoot Elkies28.K28Z037.datum645.translatedRoot
    Elkies28.K28Z037.datum643.exponent Elkies28.K28Z037.datum644.exponent Elkies28.K28Z037.datum645.exponent
    Elkies28.K28Z037.datum643.root Elkies28.K28Z037.datum644.root Elkies28.K28Z037.datum645.root
    85060 85061 85062
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum643 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum643 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum643 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum643 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum643 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum644 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum644 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum644 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum644 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum644 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum645 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum645 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum645 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum645 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum645 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85062, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147870) =
      [(85060, 2), (85061, 2), (85062, 2)])

/-- Fully split scalar CSR row 147871, above 1091617. -/
theorem row_147871 : ordinaryPi (FullData.A.row (147871 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1091617) := ⟨Elkies28.K28Z037.datum654.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147871 : Fin 149155) 1091617
    Elkies28.K28Z037.datum654.translatedRoot Elkies28.K28Z037.datum655.translatedRoot Elkies28.K28Z037.datum656.translatedRoot
    Elkies28.K28Z037.datum654.exponent Elkies28.K28Z037.datum655.exponent Elkies28.K28Z037.datum656.exponent
    Elkies28.K28Z037.datum654.root Elkies28.K28Z037.datum655.root Elkies28.K28Z037.datum656.root
    85071 85072 85073
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum654 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum654 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum654 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum655 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum655 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum655 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum655 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum655 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85072, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum656 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum656 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum656 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum656 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum656 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85073, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147871) =
      [(85071, 2), (85072, 2), (85073, 2)])

/-- Fully split scalar CSR row 147872, above 1091663. -/
theorem row_147872 : ordinaryPi (FullData.A.row (147872 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1091663) := ⟨Elkies28.K28Z037.datum658.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147872 : Fin 149155) 1091663
    Elkies28.K28Z037.datum658.translatedRoot Elkies28.K28Z037.datum659.translatedRoot Elkies28.K28Z037.datum660.translatedRoot
    Elkies28.K28Z037.datum658.exponent Elkies28.K28Z037.datum659.exponent Elkies28.K28Z037.datum660.exponent
    Elkies28.K28Z037.datum658.root Elkies28.K28Z037.datum659.root Elkies28.K28Z037.datum660.root
    85075 85076 85077
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum658 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum658 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum658 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum658 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum658 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85075, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum659 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum659 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum659 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum659 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum659 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85076, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum660 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum660 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum660 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum660 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum660 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85077, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147872) =
      [(85075, 2), (85076, 2), (85077, 2)])

/-- Fully split scalar CSR row 147873, above 1091687. -/
theorem row_147873 : ordinaryPi (FullData.A.row (147873 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1091687) := ⟨Elkies28.K28Z037.datum662.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147873 : Fin 149155) 1091687
    Elkies28.K28Z037.datum662.translatedRoot Elkies28.K28Z037.datum663.translatedRoot Elkies28.K28Z037.datum664.translatedRoot
    Elkies28.K28Z037.datum662.exponent Elkies28.K28Z037.datum663.exponent Elkies28.K28Z037.datum664.exponent
    Elkies28.K28Z037.datum662.root Elkies28.K28Z037.datum663.root Elkies28.K28Z037.datum664.root
    85079 85080 85081
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum662 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum662 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum662 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum662 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum662 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85079, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum663 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum663 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum663 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum663 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum663 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum664 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum664 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum664 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum664 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum664 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85081, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147873) =
      [(85079, 2), (85080, 2), (85081, 2)])

/-- Fully split scalar CSR row 147874, above 1091749. -/
theorem row_147874 : ordinaryPi (FullData.A.row (147874 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1091749) := ⟨Elkies28.K28Z037.datum668.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147874 : Fin 149155) 1091749
    Elkies28.K28Z037.datum668.translatedRoot Elkies28.K28Z037.datum669.translatedRoot Elkies28.K28Z037.datum670.translatedRoot
    Elkies28.K28Z037.datum668.exponent Elkies28.K28Z037.datum669.exponent Elkies28.K28Z037.datum670.exponent
    Elkies28.K28Z037.datum668.root Elkies28.K28Z037.datum669.root Elkies28.K28Z037.datum670.root
    85085 85086 85087
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum668 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum668 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum668 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum668 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum668 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum669 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum669 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum669 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum669 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum669 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum670 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum670 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum670 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85087, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147874) =
      [(85085, 2), (85086, 2), (85087, 2)])

/-- Fully split scalar CSR row 147875, above 1091777. -/
theorem row_147875 : ordinaryPi (FullData.A.row (147875 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1091777) := ⟨Elkies28.K28Z037.datum671.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147875 : Fin 149155) 1091777
    Elkies28.K28Z037.datum671.translatedRoot Elkies28.K28Z037.datum672.translatedRoot Elkies28.K28Z037.datum673.translatedRoot
    Elkies28.K28Z037.datum671.exponent Elkies28.K28Z037.datum672.exponent Elkies28.K28Z037.datum673.exponent
    Elkies28.K28Z037.datum671.root Elkies28.K28Z037.datum672.root Elkies28.K28Z037.datum673.root
    85088 85089 85090
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum671 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum671 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum671 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum671 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum671 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum672 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum672 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum672 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum672 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum672 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85089, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum673 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum673 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum673 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum673 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum673 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85090, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147875) =
      [(85088, 2), (85089, 2), (85090, 2)])

/-- Fully split scalar CSR row 147876, above 1091887. -/
theorem row_147876 : ordinaryPi (FullData.A.row (147876 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1091887) := ⟨Elkies28.K28Z037.datum678.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147876 : Fin 149155) 1091887
    Elkies28.K28Z037.datum678.translatedRoot Elkies28.K28Z037.datum679.translatedRoot Elkies28.K28Z037.datum680.translatedRoot
    Elkies28.K28Z037.datum678.exponent Elkies28.K28Z037.datum679.exponent Elkies28.K28Z037.datum680.exponent
    Elkies28.K28Z037.datum678.root Elkies28.K28Z037.datum679.root Elkies28.K28Z037.datum680.root
    85095 85096 85097
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum678 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum678 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum678 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum678 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum678 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum679 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum679 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum679 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum679 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum679 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum680 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum680 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum680 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85097, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147876) =
      [(85095, 2), (85096, 2), (85097, 2)])

/-- Fully split scalar CSR row 147877, above 1091957. -/
theorem row_147877 : ordinaryPi (FullData.A.row (147877 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1091957) := ⟨Elkies28.K28Z037.datum682.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147877 : Fin 149155) 1091957
    Elkies28.K28Z037.datum682.translatedRoot Elkies28.K28Z037.datum683.translatedRoot Elkies28.K28Z037.datum684.translatedRoot
    Elkies28.K28Z037.datum682.exponent Elkies28.K28Z037.datum683.exponent Elkies28.K28Z037.datum684.exponent
    Elkies28.K28Z037.datum682.root Elkies28.K28Z037.datum683.root Elkies28.K28Z037.datum684.root
    85099 85100 85101
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum682 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum682 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum682 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum683 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum683 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum683 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum683 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum683 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum684 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum684 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum684 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum684 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum684 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85101, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147877) =
      [(85099, 2), (85100, 2), (85101, 2)])

/-- Fully split scalar CSR row 147878, above 1092173. -/
theorem row_147878 : ordinaryPi (FullData.A.row (147878 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1092173) := ⟨Elkies28.K28Z037.datum697.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147878 : Fin 149155) 1092173
    Elkies28.K28Z037.datum697.translatedRoot Elkies28.K28Z037.datum698.translatedRoot Elkies28.K28Z037.datum699.translatedRoot
    Elkies28.K28Z037.datum697.exponent Elkies28.K28Z037.datum698.exponent Elkies28.K28Z037.datum699.exponent
    Elkies28.K28Z037.datum697.root Elkies28.K28Z037.datum698.root Elkies28.K28Z037.datum699.root
    85114 85115 85116
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum697 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum697 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum697 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum698 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum698 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum698 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum698 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum698 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum699 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum699 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum699 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85116, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147878) =
      [(85114, 2), (85115, 2), (85116, 2)])

/-- Fully split scalar CSR row 147879, above 1092229. -/
theorem row_147879 : ordinaryPi (FullData.A.row (147879 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1092229) := ⟨Elkies28.K28Z037.datum703.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147879 : Fin 149155) 1092229
    Elkies28.K28Z037.datum703.translatedRoot Elkies28.K28Z037.datum704.translatedRoot Elkies28.K28Z037.datum705.translatedRoot
    Elkies28.K28Z037.datum703.exponent Elkies28.K28Z037.datum704.exponent Elkies28.K28Z037.datum705.exponent
    Elkies28.K28Z037.datum703.root Elkies28.K28Z037.datum704.root Elkies28.K28Z037.datum705.root
    85120 85121 85122
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum703 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum703 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum703 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum703 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum703 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum704 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum704 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum704 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum704 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum704 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum705 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum705 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum705 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum705 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum705 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85122, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147879) =
      [(85120, 2), (85121, 2), (85122, 2)])

/-- Fully split scalar CSR row 147880, above 1092353. -/
theorem row_147880 : ordinaryPi (FullData.A.row (147880 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1092353) := ⟨Elkies28.K28Z037.datum710.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147880 : Fin 149155) 1092353
    Elkies28.K28Z037.datum710.translatedRoot Elkies28.K28Z037.datum711.translatedRoot Elkies28.K28Z037.datum712.translatedRoot
    Elkies28.K28Z037.datum710.exponent Elkies28.K28Z037.datum711.exponent Elkies28.K28Z037.datum712.exponent
    Elkies28.K28Z037.datum710.root Elkies28.K28Z037.datum711.root Elkies28.K28Z037.datum712.root
    85127 85128 85129
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum710 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum710 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum710 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum711 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum711 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum711 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum712 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum712 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum712 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85129, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147880) =
      [(85127, 2), (85128, 2), (85129, 2)])

/-- Fully split scalar CSR row 147881, above 1092379. -/
theorem row_147881 : ordinaryPi (FullData.A.row (147881 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1092379) := ⟨Elkies28.K28Z037.datum715.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147881 : Fin 149155) 1092379
    Elkies28.K28Z037.datum715.translatedRoot Elkies28.K28Z037.datum716.translatedRoot Elkies28.K28Z037.datum717.translatedRoot
    Elkies28.K28Z037.datum715.exponent Elkies28.K28Z037.datum716.exponent Elkies28.K28Z037.datum717.exponent
    Elkies28.K28Z037.datum715.root Elkies28.K28Z037.datum716.root Elkies28.K28Z037.datum717.root
    85132 85133 85134
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum715 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum715 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum715 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum715 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum715 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum716 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum716 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum716 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum716 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum716 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum717 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum717 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum717 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum717 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum717 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85134, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147881) =
      [(85132, 2), (85133, 2), (85134, 2)])

/-- Fully split scalar CSR row 147882, above 1092583. -/
theorem row_147882 : ordinaryPi (FullData.A.row (147882 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1092583) := ⟨Elkies28.K28Z037.datum727.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147882 : Fin 149155) 1092583
    Elkies28.K28Z037.datum727.translatedRoot Elkies28.K28Z037.datum728.translatedRoot Elkies28.K28Z037.datum729.translatedRoot
    Elkies28.K28Z037.datum727.exponent Elkies28.K28Z037.datum728.exponent Elkies28.K28Z037.datum729.exponent
    Elkies28.K28Z037.datum727.root Elkies28.K28Z037.datum728.root Elkies28.K28Z037.datum729.root
    85144 85145 85146
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum727 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum727 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum727 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum727 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum727 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum728 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum728 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum728 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum728 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum728 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum729 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum729 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum729 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum729 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum729 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85146, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147882) =
      [(85144, 2), (85145, 2), (85146, 2)])

/-- Fully split scalar CSR row 147883, above 1092629. -/
theorem row_147883 : ordinaryPi (FullData.A.row (147883 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1092629) := ⟨Elkies28.K28Z037.datum731.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147883 : Fin 149155) 1092629
    Elkies28.K28Z037.datum731.translatedRoot Elkies28.K28Z037.datum732.translatedRoot Elkies28.K28Z037.datum733.translatedRoot
    Elkies28.K28Z037.datum731.exponent Elkies28.K28Z037.datum732.exponent Elkies28.K28Z037.datum733.exponent
    Elkies28.K28Z037.datum731.root Elkies28.K28Z037.datum732.root Elkies28.K28Z037.datum733.root
    85148 85149 85150
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum731 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum731 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum731 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum731 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum731 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum732 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum732 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum732 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum732 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum732 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum733 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum733 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum733 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum733 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum733 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85150, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147883) =
      [(85148, 2), (85149, 2), (85150, 2)])

/-- Fully split scalar CSR row 147884, above 1092757. -/
theorem row_147884 : ordinaryPi (FullData.A.row (147884 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1092757) := ⟨Elkies28.K28Z037.datum740.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147884 : Fin 149155) 1092757
    Elkies28.K28Z037.datum740.translatedRoot Elkies28.K28Z037.datum741.translatedRoot Elkies28.K28Z037.datum742.translatedRoot
    Elkies28.K28Z037.datum740.exponent Elkies28.K28Z037.datum741.exponent Elkies28.K28Z037.datum742.exponent
    Elkies28.K28Z037.datum740.root Elkies28.K28Z037.datum741.root Elkies28.K28Z037.datum742.root
    85157 85158 85159
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum740 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum740 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum740 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum740 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum740 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum741 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum741 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum741 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum741 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum741 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum742 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum742 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum742 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum742 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum742 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85159, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147884) =
      [(85157, 2), (85158, 2), (85159, 2)])

/-- Fully split scalar CSR row 147885, above 1092853. -/
theorem row_147885 : ordinaryPi (FullData.A.row (147885 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1092853) := ⟨Elkies28.K28Z037.datum746.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147885 : Fin 149155) 1092853
    Elkies28.K28Z037.datum746.translatedRoot Elkies28.K28Z037.datum747.translatedRoot Elkies28.K28Z037.datum748.translatedRoot
    Elkies28.K28Z037.datum746.exponent Elkies28.K28Z037.datum747.exponent Elkies28.K28Z037.datum748.exponent
    Elkies28.K28Z037.datum746.root Elkies28.K28Z037.datum747.root Elkies28.K28Z037.datum748.root
    85163 85164 85165
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum746 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum746 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum746 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum747 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum747 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum747 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum748 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum748 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum748 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85165, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147885) =
      [(85163, 2), (85164, 2), (85165, 2)])

/-- Fully split scalar CSR row 147886, above 1092893. -/
theorem row_147886 : ordinaryPi (FullData.A.row (147886 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1092893) := ⟨Elkies28.K28Z037.datum749.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147886 : Fin 149155) 1092893
    Elkies28.K28Z037.datum749.translatedRoot Elkies28.K28Z037.datum750.translatedRoot Elkies28.K28Z037.datum751.translatedRoot
    Elkies28.K28Z037.datum749.exponent Elkies28.K28Z037.datum750.exponent Elkies28.K28Z037.datum751.exponent
    Elkies28.K28Z037.datum749.root Elkies28.K28Z037.datum750.root Elkies28.K28Z037.datum751.root
    85166 85167 85168
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum749 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum749 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum749 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum749 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum749 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum750 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum750 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum750 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum750 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum750 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85167, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum751 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum751 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum751 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum751 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum751 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85168, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147886) =
      [(85166, 2), (85167, 2), (85168, 2)])

/-- Fully split scalar CSR row 147887, above 1092929. -/
theorem row_147887 : ordinaryPi (FullData.A.row (147887 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1092929) := ⟨Elkies28.K28Z037.datum754.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147887 : Fin 149155) 1092929
    Elkies28.K28Z037.datum754.translatedRoot Elkies28.K28Z037.datum755.translatedRoot Elkies28.K28Z037.datum756.translatedRoot
    Elkies28.K28Z037.datum754.exponent Elkies28.K28Z037.datum755.exponent Elkies28.K28Z037.datum756.exponent
    Elkies28.K28Z037.datum754.root Elkies28.K28Z037.datum755.root Elkies28.K28Z037.datum756.root
    85171 85172 85173
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum754 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum754 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum754 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum754 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum754 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum755 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum755 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum755 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum755 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum755 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum756 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum756 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum756 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum756 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum756 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85173, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147887) =
      [(85171, 2), (85172, 2), (85173, 2)])

/-- Fully split scalar CSR row 147888, above 1092961. -/
theorem row_147888 : ordinaryPi (FullData.A.row (147888 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1092961) := ⟨Elkies28.K28Z037.datum757.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147888 : Fin 149155) 1092961
    Elkies28.K28Z037.datum757.translatedRoot Elkies28.K28Z037.datum758.translatedRoot Elkies28.K28Z037.datum759.translatedRoot
    Elkies28.K28Z037.datum757.exponent Elkies28.K28Z037.datum758.exponent Elkies28.K28Z037.datum759.exponent
    Elkies28.K28Z037.datum757.root Elkies28.K28Z037.datum758.root Elkies28.K28Z037.datum759.root
    85174 85175 85176
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum757 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum757 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum757 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum757 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum757 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum758 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum758 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum758 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum758 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum758 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum759 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum759 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum759 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum759 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum759 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85176, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147888) =
      [(85174, 2), (85175, 2), (85176, 2)])

/-- Fully split scalar CSR row 147889, above 1092991. -/
theorem row_147889 : ordinaryPi (FullData.A.row (147889 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1092991) := ⟨Elkies28.K28Z037.datum760.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147889 : Fin 149155) 1092991
    Elkies28.K28Z037.datum760.translatedRoot Elkies28.K28Z037.datum761.translatedRoot Elkies28.K28Z037.datum762.translatedRoot
    Elkies28.K28Z037.datum760.exponent Elkies28.K28Z037.datum761.exponent Elkies28.K28Z037.datum762.exponent
    Elkies28.K28Z037.datum760.root Elkies28.K28Z037.datum761.root Elkies28.K28Z037.datum762.root
    85177 85178 85179
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum760 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum760 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum760 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum760 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum760 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum761 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum761 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum761 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum762 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum762 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum762 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum762 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum762 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85179, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147889) =
      [(85177, 2), (85178, 2), (85179, 2)])

/-- Fully split scalar CSR row 147890, above 1093087. -/
theorem row_147890 : ordinaryPi (FullData.A.row (147890 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1093087) := ⟨Elkies28.K28Z037.datum767.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147890 : Fin 149155) 1093087
    Elkies28.K28Z037.datum767.translatedRoot Elkies28.K28Z037.datum768.translatedRoot Elkies28.K28Z037.datum769.translatedRoot
    Elkies28.K28Z037.datum767.exponent Elkies28.K28Z037.datum768.exponent Elkies28.K28Z037.datum769.exponent
    Elkies28.K28Z037.datum767.root Elkies28.K28Z037.datum768.root Elkies28.K28Z037.datum769.root
    85184 85185 85186
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum767 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum767 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum767 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum767 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum767 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum768 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum768 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum768 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum768 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum768 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum769 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum769 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum769 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum769 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum769 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85186, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147890) =
      [(85184, 2), (85185, 2), (85186, 2)])

/-- Fully split scalar CSR row 147891, above 1093129. -/
theorem row_147891 : ordinaryPi (FullData.A.row (147891 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1093129) := ⟨Elkies28.K28Z037.datum771.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147891 : Fin 149155) 1093129
    Elkies28.K28Z037.datum771.translatedRoot Elkies28.K28Z037.datum772.translatedRoot Elkies28.K28Z037.datum773.translatedRoot
    Elkies28.K28Z037.datum771.exponent Elkies28.K28Z037.datum772.exponent Elkies28.K28Z037.datum773.exponent
    Elkies28.K28Z037.datum771.root Elkies28.K28Z037.datum772.root Elkies28.K28Z037.datum773.root
    85188 85189 85190
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum771 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum771 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum771 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum771 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum771 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum772 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum772 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum772 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum772 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum772 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum773 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum773 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum773 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85190, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147891) =
      [(85188, 2), (85189, 2), (85190, 2)])

/-- Fully split scalar CSR row 147892, above 1093237. -/
theorem row_147892 : ordinaryPi (FullData.A.row (147892 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1093237) := ⟨Elkies28.K28Z037.datum780.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147892 : Fin 149155) 1093237
    Elkies28.K28Z037.datum780.translatedRoot Elkies28.K28Z037.datum781.translatedRoot Elkies28.K28Z037.datum782.translatedRoot
    Elkies28.K28Z037.datum780.exponent Elkies28.K28Z037.datum781.exponent Elkies28.K28Z037.datum782.exponent
    Elkies28.K28Z037.datum780.root Elkies28.K28Z037.datum781.root Elkies28.K28Z037.datum782.root
    85197 85198 85199
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum780 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum780 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum780 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum781 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum781 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum781 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum782 ∈ Elkies28.K28C425.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum782 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum782 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum782 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum782 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85199, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147892) =
      [(85197, 2), (85198, 2), (85199, 2)])

/-- Fully split scalar CSR row 147893, above 1093357. -/
theorem row_147893 : ordinaryPi (FullData.A.row (147893 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1093357) := ⟨Elkies28.K28Z037.datum789.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147893 : Fin 149155) 1093357
    Elkies28.K28Z037.datum789.translatedRoot Elkies28.K28Z037.datum790.translatedRoot Elkies28.K28Z037.datum791.translatedRoot
    Elkies28.K28Z037.datum789.exponent Elkies28.K28Z037.datum790.exponent Elkies28.K28Z037.datum791.exponent
    Elkies28.K28Z037.datum789.root Elkies28.K28Z037.datum790.root Elkies28.K28Z037.datum791.root
    85206 85207 85208
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum789 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum789 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum789 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum790 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum790 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum790 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum790 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum790 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum791 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum791 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum791 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum791 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum791 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85208, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147893) =
      [(85206, 2), (85207, 2), (85208, 2)])

/-- Fully split scalar CSR row 147894, above 1093427. -/
theorem row_147894 : ordinaryPi (FullData.A.row (147894 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1093427) := ⟨Elkies28.K28Z037.datum796.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147894 : Fin 149155) 1093427
    Elkies28.K28Z037.datum796.translatedRoot Elkies28.K28Z037.datum797.translatedRoot Elkies28.K28Z037.datum798.translatedRoot
    Elkies28.K28Z037.datum796.exponent Elkies28.K28Z037.datum797.exponent Elkies28.K28Z037.datum798.exponent
    Elkies28.K28Z037.datum796.root Elkies28.K28Z037.datum797.root Elkies28.K28Z037.datum798.root
    85213 85214 85215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum796 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum796 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum796 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum797 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum797 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum797 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum798 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum798 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum798 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147894) =
      [(85213, 2), (85214, 2), (85215, 2)])

/-- Fully split scalar CSR row 147895, above 1093553. -/
theorem row_147895 : ordinaryPi (FullData.A.row (147895 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1093553) := ⟨Elkies28.K28Z037.datum804.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147895 : Fin 149155) 1093553
    Elkies28.K28Z037.datum804.translatedRoot Elkies28.K28Z037.datum805.translatedRoot Elkies28.K28Z037.datum806.translatedRoot
    Elkies28.K28Z037.datum804.exponent Elkies28.K28Z037.datum805.exponent Elkies28.K28Z037.datum806.exponent
    Elkies28.K28Z037.datum804.root Elkies28.K28Z037.datum805.root Elkies28.K28Z037.datum806.root
    85221 85222 85223
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum804 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum804 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum804 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum805 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum805 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum805 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum806 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum806 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum806 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum806 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum806 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85223, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147895) =
      [(85221, 2), (85222, 2), (85223, 2)])

/-- Fully split scalar CSR row 147896, above 1093679. -/
theorem row_147896 : ordinaryPi (FullData.A.row (147896 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1093679) := ⟨Elkies28.K28Z037.datum814.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147896 : Fin 149155) 1093679
    Elkies28.K28Z037.datum814.translatedRoot Elkies28.K28Z037.datum815.translatedRoot Elkies28.K28Z037.datum816.translatedRoot
    Elkies28.K28Z037.datum814.exponent Elkies28.K28Z037.datum815.exponent Elkies28.K28Z037.datum816.exponent
    Elkies28.K28Z037.datum814.root Elkies28.K28Z037.datum815.root Elkies28.K28Z037.datum816.root
    85231 85232 85233
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum814 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum814 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum814 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum814 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum814 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum815 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum815 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum815 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum815 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum815 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum816 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum816 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum816 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum816 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum816 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85233, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147896) =
      [(85231, 2), (85232, 2), (85233, 2)])

/-- Fully split scalar CSR row 147897, above 1093907. -/
theorem row_147897 : ordinaryPi (FullData.A.row (147897 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1093907) := ⟨Elkies28.K28Z037.datum829.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147897 : Fin 149155) 1093907
    Elkies28.K28Z037.datum829.translatedRoot Elkies28.K28Z037.datum830.translatedRoot Elkies28.K28Z037.datum831.translatedRoot
    Elkies28.K28Z037.datum829.exponent Elkies28.K28Z037.datum830.exponent Elkies28.K28Z037.datum831.exponent
    Elkies28.K28Z037.datum829.root Elkies28.K28Z037.datum830.root Elkies28.K28Z037.datum831.root
    85246 85247 85248
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum829 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum829 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum829 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum829 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum829 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85246, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum830 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum830 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum830 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum830 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum830 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum831 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum831 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum831 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum831 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum831 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85248, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147897) =
      [(85246, 2), (85247, 2), (85248, 2)])

/-- Fully split scalar CSR row 147898, above 1093951. -/
theorem row_147898 : ordinaryPi (FullData.A.row (147898 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1093951) := ⟨Elkies28.K28Z037.datum834.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147898 : Fin 149155) 1093951
    Elkies28.K28Z037.datum834.translatedRoot Elkies28.K28Z037.datum835.translatedRoot Elkies28.K28Z037.datum836.translatedRoot
    Elkies28.K28Z037.datum834.exponent Elkies28.K28Z037.datum835.exponent Elkies28.K28Z037.datum836.exponent
    Elkies28.K28Z037.datum834.root Elkies28.K28Z037.datum835.root Elkies28.K28Z037.datum836.root
    85251 85252 85253
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum834 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum834 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum834 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum834 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum834 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum835 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum835 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum835 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum835 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum835 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum836 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum836 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum836 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85253, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147898) =
      [(85251, 2), (85252, 2), (85253, 2)])

/-- Fully split scalar CSR row 147899, above 1093997. -/
theorem row_147899 : ordinaryPi (FullData.A.row (147899 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1093997) := ⟨Elkies28.K28Z037.datum840.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147899 : Fin 149155) 1093997
    Elkies28.K28Z037.datum840.translatedRoot Elkies28.K28Z037.datum841.translatedRoot Elkies28.K28Z037.datum842.translatedRoot
    Elkies28.K28Z037.datum840.exponent Elkies28.K28Z037.datum841.exponent Elkies28.K28Z037.datum842.exponent
    Elkies28.K28Z037.datum840.root Elkies28.K28Z037.datum841.root Elkies28.K28Z037.datum842.root
    85257 85258 85259
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum840 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum840 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum840 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum840 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum840 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85257, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum841 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum841 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum841 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum841 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum841 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum842 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum842 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum842 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum842 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum842 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85259, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147899) =
      [(85257, 2), (85258, 2), (85259, 2)])

/-- Fully split scalar CSR row 147900, above 1094089. -/
theorem row_147900 : ordinaryPi (FullData.A.row (147900 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1094089) := ⟨Elkies28.K28Z037.datum850.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147900 : Fin 149155) 1094089
    Elkies28.K28Z037.datum850.translatedRoot Elkies28.K28Z037.datum851.translatedRoot Elkies28.K28Z037.datum852.translatedRoot
    Elkies28.K28Z037.datum850.exponent Elkies28.K28Z037.datum851.exponent Elkies28.K28Z037.datum852.exponent
    Elkies28.K28Z037.datum850.root Elkies28.K28Z037.datum851.root Elkies28.K28Z037.datum852.root
    85267 85268 85269
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum850 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum850 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum850 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum850 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum850 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum851 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum851 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum851 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum851 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum851 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum852 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum852 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum852 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum852 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum852 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85269, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147900) =
      [(85267, 2), (85268, 2), (85269, 2)])

/-- Fully split scalar CSR row 147901, above 1094101. -/
theorem row_147901 : ordinaryPi (FullData.A.row (147901 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1094101) := ⟨Elkies28.K28Z037.datum853.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147901 : Fin 149155) 1094101
    Elkies28.K28Z037.datum853.translatedRoot Elkies28.K28Z037.datum854.translatedRoot Elkies28.K28Z037.datum855.translatedRoot
    Elkies28.K28Z037.datum853.exponent Elkies28.K28Z037.datum854.exponent Elkies28.K28Z037.datum855.exponent
    Elkies28.K28Z037.datum853.root Elkies28.K28Z037.datum854.root Elkies28.K28Z037.datum855.root
    85270 85271 85272
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum853 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum853 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum853 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum853 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum853 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85270, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum854 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum854 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum854 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum854 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum854 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum855 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum855 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum855 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum855 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum855 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85272, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147901) =
      [(85270, 2), (85271, 2), (85272, 2)])

/-- Fully split scalar CSR row 147902, above 1094293. -/
theorem row_147902 : ordinaryPi (FullData.A.row (147902 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1094293) := ⟨Elkies28.K28Z037.datum863.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147902 : Fin 149155) 1094293
    Elkies28.K28Z037.datum863.translatedRoot Elkies28.K28Z037.datum864.translatedRoot Elkies28.K28Z037.datum865.translatedRoot
    Elkies28.K28Z037.datum863.exponent Elkies28.K28Z037.datum864.exponent Elkies28.K28Z037.datum865.exponent
    Elkies28.K28Z037.datum863.root Elkies28.K28Z037.datum864.root Elkies28.K28Z037.datum865.root
    85280 85281 85282
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum863 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum863 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum863 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum863 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum863 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85280, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum864 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum864 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum864 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum864 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum864 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum865 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum865 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum865 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum865 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum865 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85282, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147902) =
      [(85280, 2), (85281, 2), (85282, 2)])

/-- Fully split scalar CSR row 147903, above 1094371. -/
theorem row_147903 : ordinaryPi (FullData.A.row (147903 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1094371) := ⟨Elkies28.K28Z037.datum868.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147903 : Fin 149155) 1094371
    Elkies28.K28Z037.datum868.translatedRoot Elkies28.K28Z037.datum869.translatedRoot Elkies28.K28Z037.datum870.translatedRoot
    Elkies28.K28Z037.datum868.exponent Elkies28.K28Z037.datum869.exponent Elkies28.K28Z037.datum870.exponent
    Elkies28.K28Z037.datum868.root Elkies28.K28Z037.datum869.root Elkies28.K28Z037.datum870.root
    85285 85286 85287
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum868 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum868 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum868 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum868 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum868 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85285, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum869 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum869 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum869 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum869 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum869 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum870 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum870 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum870 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum870 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum870 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85287, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147903) =
      [(85285, 2), (85286, 2), (85287, 2)])

/-- Fully split scalar CSR row 147904, above 1094407. -/
theorem row_147904 : ordinaryPi (FullData.A.row (147904 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1094407) := ⟨Elkies28.K28Z037.datum872.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147904 : Fin 149155) 1094407
    Elkies28.K28Z037.datum872.translatedRoot Elkies28.K28Z037.datum873.translatedRoot Elkies28.K28Z037.datum874.translatedRoot
    Elkies28.K28Z037.datum872.exponent Elkies28.K28Z037.datum873.exponent Elkies28.K28Z037.datum874.exponent
    Elkies28.K28Z037.datum872.root Elkies28.K28Z037.datum873.root Elkies28.K28Z037.datum874.root
    85289 85290 85291
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum872 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum872 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum872 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum873 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum873 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum873 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum873 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum873 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum874 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum874 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum874 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum874 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum874 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85291, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147904) =
      [(85289, 2), (85290, 2), (85291, 2)])

/-- Fully split scalar CSR row 147905, above 1094453. -/
theorem row_147905 : ordinaryPi (FullData.A.row (147905 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1094453) := ⟨Elkies28.K28Z037.datum877.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147905 : Fin 149155) 1094453
    Elkies28.K28Z037.datum877.translatedRoot Elkies28.K28Z037.datum878.translatedRoot Elkies28.K28Z037.datum879.translatedRoot
    Elkies28.K28Z037.datum877.exponent Elkies28.K28Z037.datum878.exponent Elkies28.K28Z037.datum879.exponent
    Elkies28.K28Z037.datum877.root Elkies28.K28Z037.datum878.root Elkies28.K28Z037.datum879.root
    85294 85295 85296
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum877 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum877 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum877 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum877 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum877 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum878 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum878 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum878 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum878 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum878 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85295, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum879 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum879 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum879 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum879 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum879 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85296, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147905) =
      [(85294, 2), (85295, 2), (85296, 2)])

/-- Fully split scalar CSR row 147906, above 1094531. -/
theorem row_147906 : ordinaryPi (FullData.A.row (147906 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1094531) := ⟨Elkies28.K28Z037.datum883.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147906 : Fin 149155) 1094531
    Elkies28.K28Z037.datum883.translatedRoot Elkies28.K28Z037.datum884.translatedRoot Elkies28.K28Z037.datum885.translatedRoot
    Elkies28.K28Z037.datum883.exponent Elkies28.K28Z037.datum884.exponent Elkies28.K28Z037.datum885.exponent
    Elkies28.K28Z037.datum883.root Elkies28.K28Z037.datum884.root Elkies28.K28Z037.datum885.root
    85300 85301 85302
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum883 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum883 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum883 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum883 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum883 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum884 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum884 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum884 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum884 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum884 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum885 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum885 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum885 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85302, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147906) =
      [(85300, 2), (85301, 2), (85302, 2)])

/-- Fully split scalar CSR row 147907, above 1094549. -/
theorem row_147907 : ordinaryPi (FullData.A.row (147907 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1094549) := ⟨Elkies28.K28Z037.datum887.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147907 : Fin 149155) 1094549
    Elkies28.K28Z037.datum887.translatedRoot Elkies28.K28Z037.datum888.translatedRoot Elkies28.K28Z037.datum889.translatedRoot
    Elkies28.K28Z037.datum887.exponent Elkies28.K28Z037.datum888.exponent Elkies28.K28Z037.datum889.exponent
    Elkies28.K28Z037.datum887.root Elkies28.K28Z037.datum888.root Elkies28.K28Z037.datum889.root
    85304 85305 85306
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum887 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum887 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum887 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum888 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum888 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum888 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum888 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum888 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum889 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum889 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum889 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum889 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum889 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85306, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147907) =
      [(85304, 2), (85305, 2), (85306, 2)])

/-- Fully split scalar CSR row 147908, above 1094573. -/
theorem row_147908 : ordinaryPi (FullData.A.row (147908 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1094573) := ⟨Elkies28.K28Z037.datum893.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147908 : Fin 149155) 1094573
    Elkies28.K28Z037.datum893.translatedRoot Elkies28.K28Z037.datum894.translatedRoot Elkies28.K28Z037.datum895.translatedRoot
    Elkies28.K28Z037.datum893.exponent Elkies28.K28Z037.datum894.exponent Elkies28.K28Z037.datum895.exponent
    Elkies28.K28Z037.datum893.root Elkies28.K28Z037.datum894.root Elkies28.K28Z037.datum895.root
    85310 85311 85312
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum893 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum893 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum893 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum894 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum894 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum894 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum894 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum894 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85311, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum895 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum895 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum895 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum895 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum895 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85312, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147908) =
      [(85310, 2), (85311, 2), (85312, 2)])

/-- Fully split scalar CSR row 147909, above 1094629. -/
theorem row_147909 : ordinaryPi (FullData.A.row (147909 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1094629) := ⟨Elkies28.K28Z037.datum897.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147909 : Fin 149155) 1094629
    Elkies28.K28Z037.datum897.translatedRoot Elkies28.K28Z037.datum898.translatedRoot Elkies28.K28Z037.datum899.translatedRoot
    Elkies28.K28Z037.datum897.exponent Elkies28.K28Z037.datum898.exponent Elkies28.K28Z037.datum899.exponent
    Elkies28.K28Z037.datum897.root Elkies28.K28Z037.datum898.root Elkies28.K28Z037.datum899.root
    85314 85315 85316
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum897 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum897 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum897 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum898 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum898 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum898 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum898 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum898 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum899 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum899 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum899 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85316, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147909) =
      [(85314, 2), (85315, 2), (85316, 2)])

/-- Fully split scalar CSR row 147910, above 1094669. -/
theorem row_147910 : ordinaryPi (FullData.A.row (147910 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1094669) := ⟨Elkies28.K28Z037.datum901.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147910 : Fin 149155) 1094669
    Elkies28.K28Z037.datum901.translatedRoot Elkies28.K28Z037.datum902.translatedRoot Elkies28.K28Z037.datum903.translatedRoot
    Elkies28.K28Z037.datum901.exponent Elkies28.K28Z037.datum902.exponent Elkies28.K28Z037.datum903.exponent
    Elkies28.K28Z037.datum901.root Elkies28.K28Z037.datum902.root Elkies28.K28Z037.datum903.root
    85318 85319 85320
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum901 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum901 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum901 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum901 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum901 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum902 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum902 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum902 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum902 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum902 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum903 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum903 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum903 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum903 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum903 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85320, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147910) =
      [(85318, 2), (85319, 2), (85320, 2)])

/-- Fully split scalar CSR row 147911, above 1094773. -/
theorem row_147911 : ordinaryPi (FullData.A.row (147911 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1094773) := ⟨Elkies28.K28Z037.datum910.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147911 : Fin 149155) 1094773
    Elkies28.K28Z037.datum910.translatedRoot Elkies28.K28Z037.datum911.translatedRoot Elkies28.K28Z037.datum912.translatedRoot
    Elkies28.K28Z037.datum910.exponent Elkies28.K28Z037.datum911.exponent Elkies28.K28Z037.datum912.exponent
    Elkies28.K28Z037.datum910.root Elkies28.K28Z037.datum911.root Elkies28.K28Z037.datum912.root
    85327 85328 85329
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum910 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum910 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum910 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum910 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum910 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum911 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum911 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum911 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum911 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum911 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum912 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum912 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum912 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum912 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum912 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85329, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147911) =
      [(85327, 2), (85328, 2), (85329, 2)])

/-- Fully split scalar CSR row 147912, above 1094843. -/
theorem row_147912 : ordinaryPi (FullData.A.row (147912 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1094843) := ⟨Elkies28.K28Z037.datum916.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147912 : Fin 149155) 1094843
    Elkies28.K28Z037.datum916.translatedRoot Elkies28.K28Z037.datum917.translatedRoot Elkies28.K28Z037.datum918.translatedRoot
    Elkies28.K28Z037.datum916.exponent Elkies28.K28Z037.datum917.exponent Elkies28.K28Z037.datum918.exponent
    Elkies28.K28Z037.datum916.root Elkies28.K28Z037.datum917.root Elkies28.K28Z037.datum918.root
    85333 85334 85335
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum916 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum916 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum916 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum916 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum916 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum917 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum917 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum917 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85334, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum918 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum918 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum918 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85335, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147912) =
      [(85333, 2), (85334, 2), (85335, 2)])

/-- Fully split scalar CSR row 147913, above 1094983. -/
theorem row_147913 : ordinaryPi (FullData.A.row (147913 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1094983) := ⟨Elkies28.K28Z037.datum924.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147913 : Fin 149155) 1094983
    Elkies28.K28Z037.datum924.translatedRoot Elkies28.K28Z037.datum925.translatedRoot Elkies28.K28Z037.datum926.translatedRoot
    Elkies28.K28Z037.datum924.exponent Elkies28.K28Z037.datum925.exponent Elkies28.K28Z037.datum926.exponent
    Elkies28.K28Z037.datum924.root Elkies28.K28Z037.datum925.root Elkies28.K28Z037.datum926.root
    85341 85342 85343
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum924 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum924 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum924 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum925 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum925 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum925 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum926 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum926 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum926 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum926 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum926 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85343, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147913) =
      [(85341, 2), (85342, 2), (85343, 2)])

/-- Fully split scalar CSR row 147914, above 1094999. -/
theorem row_147914 : ordinaryPi (FullData.A.row (147914 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1094999) := ⟨Elkies28.K28Z037.datum927.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147914 : Fin 149155) 1094999
    Elkies28.K28Z037.datum927.translatedRoot Elkies28.K28Z037.datum928.translatedRoot Elkies28.K28Z037.datum929.translatedRoot
    Elkies28.K28Z037.datum927.exponent Elkies28.K28Z037.datum928.exponent Elkies28.K28Z037.datum929.exponent
    Elkies28.K28Z037.datum927.root Elkies28.K28Z037.datum928.root Elkies28.K28Z037.datum929.root
    85344 85345 85346
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum927 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum927 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum927 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum927 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum927 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85344, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum928 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum928 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum928 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum928 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum928 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum929 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum929 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum929 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85346, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147914) =
      [(85344, 2), (85345, 2), (85346, 2)])

/-- Fully split scalar CSR row 147915, above 1095043. -/
theorem row_147915 : ordinaryPi (FullData.A.row (147915 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1095043) := ⟨Elkies28.K28Z037.datum931.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147915 : Fin 149155) 1095043
    Elkies28.K28Z037.datum931.translatedRoot Elkies28.K28Z037.datum932.translatedRoot Elkies28.K28Z037.datum933.translatedRoot
    Elkies28.K28Z037.datum931.exponent Elkies28.K28Z037.datum932.exponent Elkies28.K28Z037.datum933.exponent
    Elkies28.K28Z037.datum931.root Elkies28.K28Z037.datum932.root Elkies28.K28Z037.datum933.root
    85348 85349 85350
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum931 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum931 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum931 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum932 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum932 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum932 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum932 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum932 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85349, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum933 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum933 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum933 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum933 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum933 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85350, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147915) =
      [(85348, 2), (85349, 2), (85350, 2)])

/-- Fully split scalar CSR row 147916, above 1095049. -/
theorem row_147916 : ordinaryPi (FullData.A.row (147916 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1095049) := ⟨Elkies28.K28Z037.datum934.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147916 : Fin 149155) 1095049
    Elkies28.K28Z037.datum934.translatedRoot Elkies28.K28Z037.datum935.translatedRoot Elkies28.K28Z037.datum936.translatedRoot
    Elkies28.K28Z037.datum934.exponent Elkies28.K28Z037.datum935.exponent Elkies28.K28Z037.datum936.exponent
    Elkies28.K28Z037.datum934.root Elkies28.K28Z037.datum935.root Elkies28.K28Z037.datum936.root
    85351 85352 85353
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum934 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum934 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum934 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum934 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum934 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum935 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum935 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum935 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum935 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum935 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum936 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum936 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum936 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum936 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum936 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85353, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147916) =
      [(85351, 2), (85352, 2), (85353, 2)])

/-- Fully split scalar CSR row 147917, above 1095067. -/
theorem row_147917 : ordinaryPi (FullData.A.row (147917 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1095067) := ⟨Elkies28.K28Z037.datum937.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147917 : Fin 149155) 1095067
    Elkies28.K28Z037.datum937.translatedRoot Elkies28.K28Z037.datum938.translatedRoot Elkies28.K28Z037.datum939.translatedRoot
    Elkies28.K28Z037.datum937.exponent Elkies28.K28Z037.datum938.exponent Elkies28.K28Z037.datum939.exponent
    Elkies28.K28Z037.datum937.root Elkies28.K28Z037.datum938.root Elkies28.K28Z037.datum939.root
    85354 85355 85356
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum937 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum937 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum937 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum937 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum937 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum938 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum938 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum938 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum938 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum938 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum939 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum939 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum939 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum939 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum939 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85356, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147917) =
      [(85354, 2), (85355, 2), (85356, 2)])

/-- Fully split scalar CSR row 147918, above 1095169. -/
theorem row_147918 : ordinaryPi (FullData.A.row (147918 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1095169) := ⟨Elkies28.K28Z037.datum941.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147918 : Fin 149155) 1095169
    Elkies28.K28Z037.datum941.translatedRoot Elkies28.K28Z037.datum942.translatedRoot Elkies28.K28Z037.datum943.translatedRoot
    Elkies28.K28Z037.datum941.exponent Elkies28.K28Z037.datum942.exponent Elkies28.K28Z037.datum943.exponent
    Elkies28.K28Z037.datum941.root Elkies28.K28Z037.datum942.root Elkies28.K28Z037.datum943.root
    85358 85359 85360
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum941 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum941 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum941 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum942 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum942 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum942 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum943 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum943 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum943 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85360, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147918) =
      [(85358, 2), (85359, 2), (85360, 2)])

/-- Fully split scalar CSR row 147919, above 1095433. -/
theorem row_147919 : ordinaryPi (FullData.A.row (147919 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1095433) := ⟨Elkies28.K28Z037.datum951.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147919 : Fin 149155) 1095433
    Elkies28.K28Z037.datum951.translatedRoot Elkies28.K28Z037.datum952.translatedRoot Elkies28.K28Z037.datum953.translatedRoot
    Elkies28.K28Z037.datum951.exponent Elkies28.K28Z037.datum952.exponent Elkies28.K28Z037.datum953.exponent
    Elkies28.K28Z037.datum951.root Elkies28.K28Z037.datum952.root Elkies28.K28Z037.datum953.root
    85368 85369 85370
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum951 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum951 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum951 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum951 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum951 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum952 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum952 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum952 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum953 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum953 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum953 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85370, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147919) =
      [(85368, 2), (85369, 2), (85370, 2)])

/-- Fully split scalar CSR row 147920, above 1095541. -/
theorem row_147920 : ordinaryPi (FullData.A.row (147920 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1095541) := ⟨Elkies28.K28Z037.datum959.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147920 : Fin 149155) 1095541
    Elkies28.K28Z037.datum959.translatedRoot Elkies28.K28Z037.datum960.translatedRoot Elkies28.K28Z037.datum961.translatedRoot
    Elkies28.K28Z037.datum959.exponent Elkies28.K28Z037.datum960.exponent Elkies28.K28Z037.datum961.exponent
    Elkies28.K28Z037.datum959.root Elkies28.K28Z037.datum960.root Elkies28.K28Z037.datum961.root
    85376 85377 85378
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum959 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum959 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum959 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum959 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum959 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum960 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum960 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum960 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum960 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum960 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum961 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum961 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum961 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85378, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147920) =
      [(85376, 2), (85377, 2), (85378, 2)])

/-- Fully split scalar CSR row 147921, above 1095551. -/
theorem row_147921 : ordinaryPi (FullData.A.row (147921 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1095551) := ⟨Elkies28.K28Z037.datum962.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147921 : Fin 149155) 1095551
    Elkies28.K28Z037.datum962.translatedRoot Elkies28.K28Z037.datum963.translatedRoot Elkies28.K28Z037.datum964.translatedRoot
    Elkies28.K28Z037.datum962.exponent Elkies28.K28Z037.datum963.exponent Elkies28.K28Z037.datum964.exponent
    Elkies28.K28Z037.datum962.root Elkies28.K28Z037.datum963.root Elkies28.K28Z037.datum964.root
    85379 85380 85381
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum962 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum962 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum962 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum963 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum963 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum963 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum964 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum964 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum964 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum964 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum964 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85381, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147921) =
      [(85379, 2), (85380, 2), (85381, 2)])

/-- Fully split scalar CSR row 147922, above 1095691. -/
theorem row_147922 : ordinaryPi (FullData.A.row (147922 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1095691) := ⟨Elkies28.K28Z037.datum967.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147922 : Fin 149155) 1095691
    Elkies28.K28Z037.datum967.translatedRoot Elkies28.K28Z037.datum968.translatedRoot Elkies28.K28Z037.datum969.translatedRoot
    Elkies28.K28Z037.datum967.exponent Elkies28.K28Z037.datum968.exponent Elkies28.K28Z037.datum969.exponent
    Elkies28.K28Z037.datum967.root Elkies28.K28Z037.datum968.root Elkies28.K28Z037.datum969.root
    85384 85385 85386
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum967 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum967 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum967 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum967 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum967 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum968 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum968 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum968 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum968 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum968 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum969 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum969 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum969 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum969 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum969 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85386, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147922) =
      [(85384, 2), (85385, 2), (85386, 2)])

/-- Fully split scalar CSR row 147923, above 1095719. -/
theorem row_147923 : ordinaryPi (FullData.A.row (147923 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1095719) := ⟨Elkies28.K28Z037.datum970.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147923 : Fin 149155) 1095719
    Elkies28.K28Z037.datum970.translatedRoot Elkies28.K28Z037.datum971.translatedRoot Elkies28.K28Z037.datum972.translatedRoot
    Elkies28.K28Z037.datum970.exponent Elkies28.K28Z037.datum971.exponent Elkies28.K28Z037.datum972.exponent
    Elkies28.K28Z037.datum970.root Elkies28.K28Z037.datum971.root Elkies28.K28Z037.datum972.root
    85387 85388 85389
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum970 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum970 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum970 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum970 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum970 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85387, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum971 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum971 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum971 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum971 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum971 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85388, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum972 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum972 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum972 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum972 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum972 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85389, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147923) =
      [(85387, 2), (85388, 2), (85389, 2)])

/-- Fully split scalar CSR row 147924, above 1095791. -/
theorem row_147924 : ordinaryPi (FullData.A.row (147924 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1095791) := ⟨Elkies28.K28Z037.datum977.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147924 : Fin 149155) 1095791
    Elkies28.K28Z037.datum977.translatedRoot Elkies28.K28Z037.datum978.translatedRoot Elkies28.K28Z037.datum979.translatedRoot
    Elkies28.K28Z037.datum977.exponent Elkies28.K28Z037.datum978.exponent Elkies28.K28Z037.datum979.exponent
    Elkies28.K28Z037.datum977.root Elkies28.K28Z037.datum978.root Elkies28.K28Z037.datum979.root
    85394 85395 85396
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum977 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum977 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum977 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum978 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum978 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum978 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum979 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum979 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum979 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85396, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147924) =
      [(85394, 2), (85395, 2), (85396, 2)])

/-- Fully split scalar CSR row 147925, above 1095793. -/
theorem row_147925 : ordinaryPi (FullData.A.row (147925 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1095793) := ⟨Elkies28.K28Z037.datum980.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147925 : Fin 149155) 1095793
    Elkies28.K28Z037.datum980.translatedRoot Elkies28.K28Z037.datum981.translatedRoot Elkies28.K28Z037.datum982.translatedRoot
    Elkies28.K28Z037.datum980.exponent Elkies28.K28Z037.datum981.exponent Elkies28.K28Z037.datum982.exponent
    Elkies28.K28Z037.datum980.root Elkies28.K28Z037.datum981.root Elkies28.K28Z037.datum982.root
    85397 85398 85399
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum980 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum980 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum980 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum980 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum980 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum981 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum981 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum981 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum981 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum981 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum982 ∈ Elkies28.K28C426.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum982 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum982 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum982 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum982 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85399, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147925) =
      [(85397, 2), (85398, 2), (85399, 2)])

/-- Fully split scalar CSR row 147926, above 1095859. -/
theorem row_147926 : ordinaryPi (FullData.A.row (147926 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1095859) := ⟨Elkies28.K28Z037.datum987.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147926 : Fin 149155) 1095859
    Elkies28.K28Z037.datum987.translatedRoot Elkies28.K28Z037.datum988.translatedRoot Elkies28.K28Z037.datum989.translatedRoot
    Elkies28.K28Z037.datum987.exponent Elkies28.K28Z037.datum988.exponent Elkies28.K28Z037.datum989.exponent
    Elkies28.K28Z037.datum987.root Elkies28.K28Z037.datum988.root Elkies28.K28Z037.datum989.root
    85404 85405 85406
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum987 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum987 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum987 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum988 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum988 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum988 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum988 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum988 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum989 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum989 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum989 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum989 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum989 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85406, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147926) =
      [(85404, 2), (85405, 2), (85406, 2)])

/-- Fully split scalar CSR row 147927, above 1095947. -/
theorem row_147927 : ordinaryPi (FullData.A.row (147927 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1095947) := ⟨Elkies28.K28Z037.datum992.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147927 : Fin 149155) 1095947
    Elkies28.K28Z037.datum992.translatedRoot Elkies28.K28Z037.datum993.translatedRoot Elkies28.K28Z037.datum994.translatedRoot
    Elkies28.K28Z037.datum992.exponent Elkies28.K28Z037.datum993.exponent Elkies28.K28Z037.datum994.exponent
    Elkies28.K28Z037.datum992.root Elkies28.K28Z037.datum993.root Elkies28.K28Z037.datum994.root
    85409 85410 85411
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum992 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum992 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum992 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum992 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum992 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum993 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum993 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum993 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum994 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum994 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum994 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85411, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147927) =
      [(85409, 2), (85410, 2), (85411, 2)])

/-- Fully split scalar CSR row 147928, above 1096057. -/
theorem row_147928 : ordinaryPi (FullData.A.row (147928 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1096057) := ⟨Elkies28.K28Z037.datum999.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147928 : Fin 149155) 1096057
    Elkies28.K28Z037.datum999.translatedRoot Elkies28.K28Z038.datum000.translatedRoot Elkies28.K28Z038.datum001.translatedRoot
    Elkies28.K28Z037.datum999.exponent Elkies28.K28Z038.datum000.exponent Elkies28.K28Z038.datum001.exponent
    Elkies28.K28Z037.datum999.root Elkies28.K28Z038.datum000.root Elkies28.K28Z038.datum001.root
    85416 85417 85418
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum999 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum999 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum999 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum000 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum000 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum000 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum001 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum001 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum001 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85418, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147928) =
      [(85416, 2), (85417, 2), (85418, 2)])

/-- Fully split scalar CSR row 147929, above 1096061. -/
theorem row_147929 : ordinaryPi (FullData.A.row (147929 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1096061) := ⟨Elkies28.K28Z038.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147929 : Fin 149155) 1096061
    Elkies28.K28Z038.datum002.translatedRoot Elkies28.K28Z038.datum003.translatedRoot Elkies28.K28Z038.datum004.translatedRoot
    Elkies28.K28Z038.datum002.exponent Elkies28.K28Z038.datum003.exponent Elkies28.K28Z038.datum004.exponent
    Elkies28.K28Z038.datum002.root Elkies28.K28Z038.datum003.root Elkies28.K28Z038.datum004.root
    85419 85420 85421
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum002 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum002 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum002 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum003 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum003 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum003 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum004 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum004 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum004 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85421, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147929) =
      [(85419, 2), (85420, 2), (85421, 2)])

/-- Fully split scalar CSR row 147930, above 1096097. -/
theorem row_147930 : ordinaryPi (FullData.A.row (147930 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1096097) := ⟨Elkies28.K28Z038.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147930 : Fin 149155) 1096097
    Elkies28.K28Z038.datum006.translatedRoot Elkies28.K28Z038.datum007.translatedRoot Elkies28.K28Z038.datum008.translatedRoot
    Elkies28.K28Z038.datum006.exponent Elkies28.K28Z038.datum007.exponent Elkies28.K28Z038.datum008.exponent
    Elkies28.K28Z038.datum006.root Elkies28.K28Z038.datum007.root Elkies28.K28Z038.datum008.root
    85423 85424 85425
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum006 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum006 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum006 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum007 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum007 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum007 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum008 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum008 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum008 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85425, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147930) =
      [(85423, 2), (85424, 2), (85425, 2)])

/-- Fully split scalar CSR row 147931, above 1096163. -/
theorem row_147931 : ordinaryPi (FullData.A.row (147931 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1096163) := ⟨Elkies28.K28Z038.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147931 : Fin 149155) 1096163
    Elkies28.K28Z038.datum013.translatedRoot Elkies28.K28Z038.datum014.translatedRoot Elkies28.K28Z038.datum015.translatedRoot
    Elkies28.K28Z038.datum013.exponent Elkies28.K28Z038.datum014.exponent Elkies28.K28Z038.datum015.exponent
    Elkies28.K28Z038.datum013.root Elkies28.K28Z038.datum014.root Elkies28.K28Z038.datum015.root
    85430 85431 85432
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum013 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum013 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum013 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum014 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum014 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum014 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum015 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum015 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum015 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85432, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147931) =
      [(85430, 2), (85431, 2), (85432, 2)])

/-- Fully split scalar CSR row 147932, above 1096267. -/
theorem row_147932 : ordinaryPi (FullData.A.row (147932 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1096267) := ⟨Elkies28.K28Z038.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147932 : Fin 149155) 1096267
    Elkies28.K28Z038.datum019.translatedRoot Elkies28.K28Z038.datum020.translatedRoot Elkies28.K28Z038.datum021.translatedRoot
    Elkies28.K28Z038.datum019.exponent Elkies28.K28Z038.datum020.exponent Elkies28.K28Z038.datum021.exponent
    Elkies28.K28Z038.datum019.root Elkies28.K28Z038.datum020.root Elkies28.K28Z038.datum021.root
    85436 85437 85438
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum019 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum019 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum019 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum020 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum020 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum020 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum021 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum021 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum021 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85438, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147932) =
      [(85436, 2), (85437, 2), (85438, 2)])

/-- Fully split scalar CSR row 147933, above 1096351. -/
theorem row_147933 : ordinaryPi (FullData.A.row (147933 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1096351) := ⟨Elkies28.K28Z038.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147933 : Fin 149155) 1096351
    Elkies28.K28Z038.datum025.translatedRoot Elkies28.K28Z038.datum026.translatedRoot Elkies28.K28Z038.datum027.translatedRoot
    Elkies28.K28Z038.datum025.exponent Elkies28.K28Z038.datum026.exponent Elkies28.K28Z038.datum027.exponent
    Elkies28.K28Z038.datum025.root Elkies28.K28Z038.datum026.root Elkies28.K28Z038.datum027.root
    85442 85443 85444
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum025 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum025 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum025 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum026 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum026 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum026 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum027 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum027 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum027 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85444, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147933) =
      [(85442, 2), (85443, 2), (85444, 2)])

/-- Fully split scalar CSR row 147934, above 1096373. -/
theorem row_147934 : ordinaryPi (FullData.A.row (147934 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1096373) := ⟨Elkies28.K28Z038.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147934 : Fin 149155) 1096373
    Elkies28.K28Z038.datum028.translatedRoot Elkies28.K28Z038.datum029.translatedRoot Elkies28.K28Z038.datum030.translatedRoot
    Elkies28.K28Z038.datum028.exponent Elkies28.K28Z038.datum029.exponent Elkies28.K28Z038.datum030.exponent
    Elkies28.K28Z038.datum028.root Elkies28.K28Z038.datum029.root Elkies28.K28Z038.datum030.root
    85445 85446 85447
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum028 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum028 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum028 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum029 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum029 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum029 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum030 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum030 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum030 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85447, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147934) =
      [(85445, 2), (85446, 2), (85447, 2)])

/-- Fully split scalar CSR row 147935, above 1096423. -/
theorem row_147935 : ordinaryPi (FullData.A.row (147935 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1096423) := ⟨Elkies28.K28Z038.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147935 : Fin 149155) 1096423
    Elkies28.K28Z038.datum033.translatedRoot Elkies28.K28Z038.datum034.translatedRoot Elkies28.K28Z038.datum035.translatedRoot
    Elkies28.K28Z038.datum033.exponent Elkies28.K28Z038.datum034.exponent Elkies28.K28Z038.datum035.exponent
    Elkies28.K28Z038.datum033.root Elkies28.K28Z038.datum034.root Elkies28.K28Z038.datum035.root
    85450 85451 85452
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum033 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum033 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum033 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum034 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum034 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum034 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum035 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum035 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum035 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85452, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147935) =
      [(85450, 2), (85451, 2), (85452, 2)])

/-- Fully split scalar CSR row 147936, above 1096477. -/
theorem row_147936 : ordinaryPi (FullData.A.row (147936 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1096477) := ⟨Elkies28.K28Z038.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147936 : Fin 149155) 1096477
    Elkies28.K28Z038.datum036.translatedRoot Elkies28.K28Z038.datum037.translatedRoot Elkies28.K28Z038.datum038.translatedRoot
    Elkies28.K28Z038.datum036.exponent Elkies28.K28Z038.datum037.exponent Elkies28.K28Z038.datum038.exponent
    Elkies28.K28Z038.datum036.root Elkies28.K28Z038.datum037.root Elkies28.K28Z038.datum038.root
    85453 85454 85455
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum036 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum036 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum036 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum037 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum037 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum037 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum038 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum038 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum038 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85455, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147936) =
      [(85453, 2), (85454, 2), (85455, 2)])

/-- Fully split scalar CSR row 147937, above 1096507. -/
theorem row_147937 : ordinaryPi (FullData.A.row (147937 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1096507) := ⟨Elkies28.K28Z038.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147937 : Fin 149155) 1096507
    Elkies28.K28Z038.datum041.translatedRoot Elkies28.K28Z038.datum042.translatedRoot Elkies28.K28Z038.datum043.translatedRoot
    Elkies28.K28Z038.datum041.exponent Elkies28.K28Z038.datum042.exponent Elkies28.K28Z038.datum043.exponent
    Elkies28.K28Z038.datum041.root Elkies28.K28Z038.datum042.root Elkies28.K28Z038.datum043.root
    85458 85459 85460
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum041 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum041 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum041 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum042 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum042 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum042 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum043 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum043 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum043 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85460, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147937) =
      [(85458, 2), (85459, 2), (85460, 2)])

/-- Fully split scalar CSR row 147938, above 1096831. -/
theorem row_147938 : ordinaryPi (FullData.A.row (147938 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1096831) := ⟨Elkies28.K28Z038.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147938 : Fin 149155) 1096831
    Elkies28.K28Z038.datum053.translatedRoot Elkies28.K28Z038.datum054.translatedRoot Elkies28.K28Z038.datum055.translatedRoot
    Elkies28.K28Z038.datum053.exponent Elkies28.K28Z038.datum054.exponent Elkies28.K28Z038.datum055.exponent
    Elkies28.K28Z038.datum053.root Elkies28.K28Z038.datum054.root Elkies28.K28Z038.datum055.root
    85470 85471 85472
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum053 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum053 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum053 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85470, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum054 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum054 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum054 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum055 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum055 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum055 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85472, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147938) =
      [(85470, 2), (85471, 2), (85472, 2)])

/-- Fully split scalar CSR row 147939, above 1096861. -/
theorem row_147939 : ordinaryPi (FullData.A.row (147939 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1096861) := ⟨Elkies28.K28Z038.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147939 : Fin 149155) 1096861
    Elkies28.K28Z038.datum058.translatedRoot Elkies28.K28Z038.datum059.translatedRoot Elkies28.K28Z038.datum060.translatedRoot
    Elkies28.K28Z038.datum058.exponent Elkies28.K28Z038.datum059.exponent Elkies28.K28Z038.datum060.exponent
    Elkies28.K28Z038.datum058.root Elkies28.K28Z038.datum059.root Elkies28.K28Z038.datum060.root
    85475 85476 85477
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum058 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum058 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum058 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum059 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum059 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum059 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum060 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum060 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum060 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85477, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147939) =
      [(85475, 2), (85476, 2), (85477, 2)])

/-- Fully split scalar CSR row 147940, above 1096883. -/
theorem row_147940 : ordinaryPi (FullData.A.row (147940 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1096883) := ⟨Elkies28.K28Z038.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147940 : Fin 149155) 1096883
    Elkies28.K28Z038.datum061.translatedRoot Elkies28.K28Z038.datum062.translatedRoot Elkies28.K28Z038.datum063.translatedRoot
    Elkies28.K28Z038.datum061.exponent Elkies28.K28Z038.datum062.exponent Elkies28.K28Z038.datum063.exponent
    Elkies28.K28Z038.datum061.root Elkies28.K28Z038.datum062.root Elkies28.K28Z038.datum063.root
    85478 85479 85480
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum061 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum061 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum061 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum062 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum062 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum062 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum063 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum063 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum063 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85480, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147940) =
      [(85478, 2), (85479, 2), (85480, 2)])

/-- Fully split scalar CSR row 147941, above 1097143. -/
theorem row_147941 : ordinaryPi (FullData.A.row (147941 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1097143) := ⟨Elkies28.K28Z038.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147941 : Fin 149155) 1097143
    Elkies28.K28Z038.datum075.translatedRoot Elkies28.K28Z038.datum076.translatedRoot Elkies28.K28Z038.datum077.translatedRoot
    Elkies28.K28Z038.datum075.exponent Elkies28.K28Z038.datum076.exponent Elkies28.K28Z038.datum077.exponent
    Elkies28.K28Z038.datum075.root Elkies28.K28Z038.datum076.root Elkies28.K28Z038.datum077.root
    85492 85493 85494
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum075 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum075 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum075 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum076 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum076 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum076 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85493, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum077 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum077 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum077 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85494, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147941) =
      [(85492, 2), (85493, 2), (85494, 2)])

/-- Fully split scalar CSR row 147942, above 1097293. -/
theorem row_147942 : ordinaryPi (FullData.A.row (147942 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1097293) := ⟨Elkies28.K28Z038.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147942 : Fin 149155) 1097293
    Elkies28.K28Z038.datum084.translatedRoot Elkies28.K28Z038.datum085.translatedRoot Elkies28.K28Z038.datum086.translatedRoot
    Elkies28.K28Z038.datum084.exponent Elkies28.K28Z038.datum085.exponent Elkies28.K28Z038.datum086.exponent
    Elkies28.K28Z038.datum084.root Elkies28.K28Z038.datum085.root Elkies28.K28Z038.datum086.root
    85501 85502 85503
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum084 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum084 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum084 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum085 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum085 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum085 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum086 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum086 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum086 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85503, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147942) =
      [(85501, 2), (85502, 2), (85503, 2)])

/-- Fully split scalar CSR row 147943, above 1097297. -/
theorem row_147943 : ordinaryPi (FullData.A.row (147943 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1097297) := ⟨Elkies28.K28Z038.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147943 : Fin 149155) 1097297
    Elkies28.K28Z038.datum087.translatedRoot Elkies28.K28Z038.datum088.translatedRoot Elkies28.K28Z038.datum089.translatedRoot
    Elkies28.K28Z038.datum087.exponent Elkies28.K28Z038.datum088.exponent Elkies28.K28Z038.datum089.exponent
    Elkies28.K28Z038.datum087.root Elkies28.K28Z038.datum088.root Elkies28.K28Z038.datum089.root
    85504 85505 85506
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum087 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum087 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum087 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum088 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum088 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum088 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85505, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum089 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum089 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum089 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85506, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147943) =
      [(85504, 2), (85505, 2), (85506, 2)])

/-- Fully split scalar CSR row 147944, above 1097321. -/
theorem row_147944 : ordinaryPi (FullData.A.row (147944 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1097321) := ⟨Elkies28.K28Z038.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147944 : Fin 149155) 1097321
    Elkies28.K28Z038.datum090.translatedRoot Elkies28.K28Z038.datum091.translatedRoot Elkies28.K28Z038.datum092.translatedRoot
    Elkies28.K28Z038.datum090.exponent Elkies28.K28Z038.datum091.exponent Elkies28.K28Z038.datum092.exponent
    Elkies28.K28Z038.datum090.root Elkies28.K28Z038.datum091.root Elkies28.K28Z038.datum092.root
    85507 85508 85509
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum090 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum090 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum090 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum091 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum091 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum091 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum092 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum092 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum092 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85509, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147944) =
      [(85507, 2), (85508, 2), (85509, 2)])

/-- Fully split scalar CSR row 147945, above 1097351. -/
theorem row_147945 : ordinaryPi (FullData.A.row (147945 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1097351) := ⟨Elkies28.K28Z038.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147945 : Fin 149155) 1097351
    Elkies28.K28Z038.datum094.translatedRoot Elkies28.K28Z038.datum095.translatedRoot Elkies28.K28Z038.datum096.translatedRoot
    Elkies28.K28Z038.datum094.exponent Elkies28.K28Z038.datum095.exponent Elkies28.K28Z038.datum096.exponent
    Elkies28.K28Z038.datum094.root Elkies28.K28Z038.datum095.root Elkies28.K28Z038.datum096.root
    85511 85512 85513
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum094 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum094 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum094 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum095 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum095 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum095 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum096 ∈ Elkies28.K28C427.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum096 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum096 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨85513, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147945) =
      [(85511, 2), (85512, 2), (85513, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
