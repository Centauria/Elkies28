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
/-- Fully split scalar CSR row 137746, above 281549. -/
theorem row_137746 : ordinaryPi (FullData.A.row (137746 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 281549) := ⟨Elkies28.K28Q017.datum326.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137746 : Fin 149155) 281549
    Elkies28.K28Q017.datum326.translatedRoot Elkies28.K28Q017.datum327.translatedRoot Elkies28.K28Q017.datum328.translatedRoot
    Elkies28.K28Q017.datum326.exponent Elkies28.K28Q017.datum327.exponent Elkies28.K28Q017.datum328.exponent
    Elkies28.K28Q017.datum326.root Elkies28.K28Q017.datum327.root Elkies28.K28Q017.datum328.root
    24543 24544 24545
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum326 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum326 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum326 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum327 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum327 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum327 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum328 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum328 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum328 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24545, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137746) =
      [(24543, 2), (24544, 2), (24545, 2)])

/-- Fully split scalar CSR row 137747, above 281579. -/
theorem row_137747 : ordinaryPi (FullData.A.row (137747 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 281579) := ⟨Elkies28.K28Q017.datum330.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137747 : Fin 149155) 281579
    Elkies28.K28Q017.datum330.translatedRoot Elkies28.K28Q017.datum331.translatedRoot Elkies28.K28Q017.datum332.translatedRoot
    Elkies28.K28Q017.datum330.exponent Elkies28.K28Q017.datum331.exponent Elkies28.K28Q017.datum332.exponent
    Elkies28.K28Q017.datum330.root Elkies28.K28Q017.datum331.root Elkies28.K28Q017.datum332.root
    24547 24548 24549
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum330 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum330 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum330 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum331 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum331 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum331 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum332 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum332 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum332 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24549, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137747) =
      [(24547, 2), (24548, 2), (24549, 2)])

/-- Fully split scalar CSR row 137748, above 281627. -/
theorem row_137748 : ordinaryPi (FullData.A.row (137748 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 281627) := ⟨Elkies28.K28Q017.datum335.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137748 : Fin 149155) 281627
    Elkies28.K28Q017.datum335.translatedRoot Elkies28.K28Q017.datum336.translatedRoot Elkies28.K28Q017.datum337.translatedRoot
    Elkies28.K28Q017.datum335.exponent Elkies28.K28Q017.datum336.exponent Elkies28.K28Q017.datum337.exponent
    Elkies28.K28Q017.datum335.root Elkies28.K28Q017.datum336.root Elkies28.K28Q017.datum337.root
    24552 24553 24554
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum335 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum335 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum335 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum336 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum336 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum336 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum337 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum337 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum337 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24554, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137748) =
      [(24552, 2), (24553, 2), (24554, 2)])

/-- Fully split scalar CSR row 137749, above 281641. -/
theorem row_137749 : ordinaryPi (FullData.A.row (137749 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 281641) := ⟨Elkies28.K28Q017.datum338.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137749 : Fin 149155) 281641
    Elkies28.K28Q017.datum338.translatedRoot Elkies28.K28Q017.datum339.translatedRoot Elkies28.K28Q017.datum340.translatedRoot
    Elkies28.K28Q017.datum338.exponent Elkies28.K28Q017.datum339.exponent Elkies28.K28Q017.datum340.exponent
    Elkies28.K28Q017.datum338.root Elkies28.K28Q017.datum339.root Elkies28.K28Q017.datum340.root
    24555 24556 24557
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum338 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum338 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum338 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum339 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum339 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum339 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum340 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum340 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum340 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24557, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137749) =
      [(24555, 2), (24556, 2), (24557, 2)])

/-- Fully split scalar CSR row 137750, above 281663. -/
theorem row_137750 : ordinaryPi (FullData.A.row (137750 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 281663) := ⟨Elkies28.K28Q017.datum342.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137750 : Fin 149155) 281663
    Elkies28.K28Q017.datum342.translatedRoot Elkies28.K28Q017.datum343.translatedRoot Elkies28.K28Q017.datum344.translatedRoot
    Elkies28.K28Q017.datum342.exponent Elkies28.K28Q017.datum343.exponent Elkies28.K28Q017.datum344.exponent
    Elkies28.K28Q017.datum342.root Elkies28.K28Q017.datum343.root Elkies28.K28Q017.datum344.root
    24559 24560 24561
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum342 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum342 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum342 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum343 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum343 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum343 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum344 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum344 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum344 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24561, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137750) =
      [(24559, 2), (24560, 2), (24561, 2)])

/-- Fully split scalar CSR row 137751, above 281717. -/
theorem row_137751 : ordinaryPi (FullData.A.row (137751 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 281717) := ⟨Elkies28.K28Q017.datum347.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137751 : Fin 149155) 281717
    Elkies28.K28Q017.datum347.translatedRoot Elkies28.K28Q017.datum348.translatedRoot Elkies28.K28Q017.datum349.translatedRoot
    Elkies28.K28Q017.datum347.exponent Elkies28.K28Q017.datum348.exponent Elkies28.K28Q017.datum349.exponent
    Elkies28.K28Q017.datum347.root Elkies28.K28Q017.datum348.root Elkies28.K28Q017.datum349.root
    24564 24565 24566
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum347 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum347 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum347 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum348 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum348 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum348 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum349 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum349 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum349 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24566, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137751) =
      [(24564, 2), (24565, 2), (24566, 2)])

/-- Fully split scalar CSR row 137752, above 281761. -/
theorem row_137752 : ordinaryPi (FullData.A.row (137752 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 281761) := ⟨Elkies28.K28Q017.datum352.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137752 : Fin 149155) 281761
    Elkies28.K28Q017.datum352.translatedRoot Elkies28.K28Q017.datum353.translatedRoot Elkies28.K28Q017.datum354.translatedRoot
    Elkies28.K28Q017.datum352.exponent Elkies28.K28Q017.datum353.exponent Elkies28.K28Q017.datum354.exponent
    Elkies28.K28Q017.datum352.root Elkies28.K28Q017.datum353.root Elkies28.K28Q017.datum354.root
    24569 24570 24571
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum352 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum352 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum352 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum353 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum353 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum353 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum354 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum354 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum354 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24571, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137752) =
      [(24569, 2), (24570, 2), (24571, 2)])

/-- Fully split scalar CSR row 137753, above 281803. -/
theorem row_137753 : ordinaryPi (FullData.A.row (137753 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 281803) := ⟨Elkies28.K28Q017.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137753 : Fin 149155) 281803
    Elkies28.K28Q017.datum359.translatedRoot Elkies28.K28Q017.datum360.translatedRoot Elkies28.K28Q017.datum361.translatedRoot
    Elkies28.K28Q017.datum359.exponent Elkies28.K28Q017.datum360.exponent Elkies28.K28Q017.datum361.exponent
    Elkies28.K28Q017.datum359.root Elkies28.K28Q017.datum360.root Elkies28.K28Q017.datum361.root
    24576 24577 24578
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum359 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum359 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum359 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum360 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum360 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum360 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum361 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum361 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum361 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24578, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137753) =
      [(24576, 2), (24577, 2), (24578, 2)])

/-- Fully split scalar CSR row 137754, above 281807. -/
theorem row_137754 : ordinaryPi (FullData.A.row (137754 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 281807) := ⟨Elkies28.K28Q017.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137754 : Fin 149155) 281807
    Elkies28.K28Q017.datum362.translatedRoot Elkies28.K28Q017.datum363.translatedRoot Elkies28.K28Q017.datum364.translatedRoot
    Elkies28.K28Q017.datum362.exponent Elkies28.K28Q017.datum363.exponent Elkies28.K28Q017.datum364.exponent
    Elkies28.K28Q017.datum362.root Elkies28.K28Q017.datum363.root Elkies28.K28Q017.datum364.root
    24579 24580 24581
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum362 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum362 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum362 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum363 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum363 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum363 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum364 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum364 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum364 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24581, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137754) =
      [(24579, 2), (24580, 2), (24581, 2)])

/-- Fully split scalar CSR row 137755, above 281849. -/
theorem row_137755 : ordinaryPi (FullData.A.row (137755 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 281849) := ⟨Elkies28.K28Q017.datum366.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137755 : Fin 149155) 281849
    Elkies28.K28Q017.datum366.translatedRoot Elkies28.K28Q017.datum367.translatedRoot Elkies28.K28Q017.datum368.translatedRoot
    Elkies28.K28Q017.datum366.exponent Elkies28.K28Q017.datum367.exponent Elkies28.K28Q017.datum368.exponent
    Elkies28.K28Q017.datum366.root Elkies28.K28Q017.datum367.root Elkies28.K28Q017.datum368.root
    24583 24584 24585
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum366 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum366 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum366 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum367 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum367 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum367 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24584, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum368 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum368 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum368 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24585, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137755) =
      [(24583, 2), (24584, 2), (24585, 2)])

/-- Fully split scalar CSR row 137756, above 281867. -/
theorem row_137756 : ordinaryPi (FullData.A.row (137756 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 281867) := ⟨Elkies28.K28Q017.datum370.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137756 : Fin 149155) 281867
    Elkies28.K28Q017.datum370.translatedRoot Elkies28.K28Q017.datum371.translatedRoot Elkies28.K28Q017.datum372.translatedRoot
    Elkies28.K28Q017.datum370.exponent Elkies28.K28Q017.datum371.exponent Elkies28.K28Q017.datum372.exponent
    Elkies28.K28Q017.datum370.root Elkies28.K28Q017.datum371.root Elkies28.K28Q017.datum372.root
    24587 24588 24589
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum370 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum370 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum370 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24587, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum371 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum371 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum371 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24588, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum372 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum372 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum372 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24589, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137756) =
      [(24587, 2), (24588, 2), (24589, 2)])

/-- Fully split scalar CSR row 137757, above 281993. -/
theorem row_137757 : ordinaryPi (FullData.A.row (137757 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 281993) := ⟨Elkies28.K28Q017.datum379.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137757 : Fin 149155) 281993
    Elkies28.K28Q017.datum379.translatedRoot Elkies28.K28Q017.datum380.translatedRoot Elkies28.K28Q017.datum381.translatedRoot
    Elkies28.K28Q017.datum379.exponent Elkies28.K28Q017.datum380.exponent Elkies28.K28Q017.datum381.exponent
    Elkies28.K28Q017.datum379.root Elkies28.K28Q017.datum380.root Elkies28.K28Q017.datum381.root
    24596 24597 24598
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum379 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum379 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum379 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum380 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum380 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum380 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum381 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum381 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum381 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24598, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137757) =
      [(24596, 2), (24597, 2), (24598, 2)])

/-- Fully split scalar CSR row 137758, above 282001. -/
theorem row_137758 : ordinaryPi (FullData.A.row (137758 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 282001) := ⟨Elkies28.K28Q017.datum382.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137758 : Fin 149155) 282001
    Elkies28.K28Q017.datum382.translatedRoot Elkies28.K28Q017.datum383.translatedRoot Elkies28.K28Q017.datum384.translatedRoot
    Elkies28.K28Q017.datum382.exponent Elkies28.K28Q017.datum383.exponent Elkies28.K28Q017.datum384.exponent
    Elkies28.K28Q017.datum382.root Elkies28.K28Q017.datum383.root Elkies28.K28Q017.datum384.root
    24599 24600 24601
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum382 ∈ Elkies28.K28C122.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum382 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum382 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum383 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum383 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum383 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24600, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum384 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum384 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum384 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24601, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137758) =
      [(24599, 2), (24600, 2), (24601, 2)])

/-- Fully split scalar CSR row 137759, above 282071. -/
theorem row_137759 : ordinaryPi (FullData.A.row (137759 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 282071) := ⟨Elkies28.K28Q017.datum388.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137759 : Fin 149155) 282071
    Elkies28.K28Q017.datum388.translatedRoot Elkies28.K28Q017.datum389.translatedRoot Elkies28.K28Q017.datum390.translatedRoot
    Elkies28.K28Q017.datum388.exponent Elkies28.K28Q017.datum389.exponent Elkies28.K28Q017.datum390.exponent
    Elkies28.K28Q017.datum388.root Elkies28.K28Q017.datum389.root Elkies28.K28Q017.datum390.root
    24605 24606 24607
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum388 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum388 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum388 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum389 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum389 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum389 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum390 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum390 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum390 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24607, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137759) =
      [(24605, 2), (24606, 2), (24607, 2)])

/-- Fully split scalar CSR row 137760, above 282313. -/
theorem row_137760 : ordinaryPi (FullData.A.row (137760 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 282313) := ⟨Elkies28.K28Q018.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137760 : Fin 149155) 282313
    Elkies28.K28Q018.datum003.translatedRoot Elkies28.K28Q018.datum004.translatedRoot Elkies28.K28Q018.datum005.translatedRoot
    Elkies28.K28Q018.datum003.exponent Elkies28.K28Q018.datum004.exponent Elkies28.K28Q018.datum005.exponent
    Elkies28.K28Q018.datum003.root Elkies28.K28Q018.datum004.root Elkies28.K28Q018.datum005.root
    24620 24621 24622
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum003 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum003 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum003 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum004 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum004 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum004 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum005 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum005 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum005 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24622, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137760) =
      [(24620, 2), (24621, 2), (24622, 2)])

/-- Fully split scalar CSR row 137761, above 282349. -/
theorem row_137761 : ordinaryPi (FullData.A.row (137761 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 282349) := ⟨Elkies28.K28Q018.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137761 : Fin 149155) 282349
    Elkies28.K28Q018.datum006.translatedRoot Elkies28.K28Q018.datum007.translatedRoot Elkies28.K28Q018.datum008.translatedRoot
    Elkies28.K28Q018.datum006.exponent Elkies28.K28Q018.datum007.exponent Elkies28.K28Q018.datum008.exponent
    Elkies28.K28Q018.datum006.root Elkies28.K28Q018.datum007.root Elkies28.K28Q018.datum008.root
    24623 24624 24625
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum006 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum006 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum006 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum007 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum007 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum007 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum008 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum008 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum008 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24625, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137761) =
      [(24623, 2), (24624, 2), (24625, 2)])

/-- Fully split scalar CSR row 137762, above 282391. -/
theorem row_137762 : ordinaryPi (FullData.A.row (137762 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 282391) := ⟨Elkies28.K28Q018.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137762 : Fin 149155) 282391
    Elkies28.K28Q018.datum011.translatedRoot Elkies28.K28Q018.datum012.translatedRoot Elkies28.K28Q018.datum013.translatedRoot
    Elkies28.K28Q018.datum011.exponent Elkies28.K28Q018.datum012.exponent Elkies28.K28Q018.datum013.exponent
    Elkies28.K28Q018.datum011.root Elkies28.K28Q018.datum012.root Elkies28.K28Q018.datum013.root
    24628 24629 24630
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum011 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum011 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum011 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum012 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum012 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum012 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum013 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum013 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum013 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24630, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137762) =
      [(24628, 2), (24629, 2), (24630, 2)])

/-- Fully split scalar CSR row 137763, above 282493. -/
theorem row_137763 : ordinaryPi (FullData.A.row (137763 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 282493) := ⟨Elkies28.K28Q018.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137763 : Fin 149155) 282493
    Elkies28.K28Q018.datum018.translatedRoot Elkies28.K28Q018.datum019.translatedRoot Elkies28.K28Q018.datum020.translatedRoot
    Elkies28.K28Q018.datum018.exponent Elkies28.K28Q018.datum019.exponent Elkies28.K28Q018.datum020.exponent
    Elkies28.K28Q018.datum018.root Elkies28.K28Q018.datum019.root Elkies28.K28Q018.datum020.root
    24635 24636 24637
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum018 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum018 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum018 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum019 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum019 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum019 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum020 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum020 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum020 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24637, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137763) =
      [(24635, 2), (24636, 2), (24637, 2)])

/-- Fully split scalar CSR row 137764, above 282683. -/
theorem row_137764 : ordinaryPi (FullData.A.row (137764 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 282683) := ⟨Elkies28.K28Q018.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137764 : Fin 149155) 282683
    Elkies28.K28Q018.datum030.translatedRoot Elkies28.K28Q018.datum031.translatedRoot Elkies28.K28Q018.datum032.translatedRoot
    Elkies28.K28Q018.datum030.exponent Elkies28.K28Q018.datum031.exponent Elkies28.K28Q018.datum032.exponent
    Elkies28.K28Q018.datum030.root Elkies28.K28Q018.datum031.root Elkies28.K28Q018.datum032.root
    24647 24648 24649
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum030 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum030 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum030 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum031 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum031 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum031 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum032 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum032 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24649, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137764) =
      [(24647, 2), (24648, 2), (24649, 2)])

/-- Fully split scalar CSR row 137765, above 282703. -/
theorem row_137765 : ordinaryPi (FullData.A.row (137765 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 282703) := ⟨Elkies28.K28Q018.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137765 : Fin 149155) 282703
    Elkies28.K28Q018.datum035.translatedRoot Elkies28.K28Q018.datum036.translatedRoot Elkies28.K28Q018.datum037.translatedRoot
    Elkies28.K28Q018.datum035.exponent Elkies28.K28Q018.datum036.exponent Elkies28.K28Q018.datum037.exponent
    Elkies28.K28Q018.datum035.root Elkies28.K28Q018.datum036.root Elkies28.K28Q018.datum037.root
    24652 24653 24654
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum035 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum035 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum035 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24652, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum036 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum036 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum036 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum037 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum037 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum037 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24654, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137765) =
      [(24652, 2), (24653, 2), (24654, 2)])

/-- Fully split scalar CSR row 137766, above 282907. -/
theorem row_137766 : ordinaryPi (FullData.A.row (137766 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 282907) := ⟨Elkies28.K28Q018.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137766 : Fin 149155) 282907
    Elkies28.K28Q018.datum048.translatedRoot Elkies28.K28Q018.datum049.translatedRoot Elkies28.K28Q018.datum050.translatedRoot
    Elkies28.K28Q018.datum048.exponent Elkies28.K28Q018.datum049.exponent Elkies28.K28Q018.datum050.exponent
    Elkies28.K28Q018.datum048.root Elkies28.K28Q018.datum049.root Elkies28.K28Q018.datum050.root
    24665 24666 24667
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum048 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum048 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum048 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum049 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum049 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum049 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum050 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum050 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum050 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24667, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137766) =
      [(24665, 2), (24666, 2), (24667, 2)])

/-- Fully split scalar CSR row 137767, above 282917. -/
theorem row_137767 : ordinaryPi (FullData.A.row (137767 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 282917) := ⟨Elkies28.K28Q018.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137767 : Fin 149155) 282917
    Elkies28.K28Q018.datum053.translatedRoot Elkies28.K28Q018.datum054.translatedRoot Elkies28.K28Q018.datum055.translatedRoot
    Elkies28.K28Q018.datum053.exponent Elkies28.K28Q018.datum054.exponent Elkies28.K28Q018.datum055.exponent
    Elkies28.K28Q018.datum053.root Elkies28.K28Q018.datum054.root Elkies28.K28Q018.datum055.root
    24670 24671 24672
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum053 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum053 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum053 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum054 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum054 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum054 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum055 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum055 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum055 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24672, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137767) =
      [(24670, 2), (24671, 2), (24672, 2)])

/-- Fully split scalar CSR row 137768, above 282991. -/
theorem row_137768 : ordinaryPi (FullData.A.row (137768 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 282991) := ⟨Elkies28.K28Q018.datum059.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137768 : Fin 149155) 282991
    Elkies28.K28Q018.datum059.translatedRoot Elkies28.K28Q018.datum060.translatedRoot Elkies28.K28Q018.datum061.translatedRoot
    Elkies28.K28Q018.datum059.exponent Elkies28.K28Q018.datum060.exponent Elkies28.K28Q018.datum061.exponent
    Elkies28.K28Q018.datum059.root Elkies28.K28Q018.datum060.root Elkies28.K28Q018.datum061.root
    24676 24677 24678
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum059 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum059 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum059 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum060 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum060 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum060 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum061 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum061 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum061 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24678, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137768) =
      [(24676, 2), (24677, 2), (24678, 2)])

/-- Fully split scalar CSR row 137769, above 283001. -/
theorem row_137769 : ordinaryPi (FullData.A.row (137769 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 283001) := ⟨Elkies28.K28Q018.datum062.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137769 : Fin 149155) 283001
    Elkies28.K28Q018.datum062.translatedRoot Elkies28.K28Q018.datum063.translatedRoot Elkies28.K28Q018.datum064.translatedRoot
    Elkies28.K28Q018.datum062.exponent Elkies28.K28Q018.datum063.exponent Elkies28.K28Q018.datum064.exponent
    Elkies28.K28Q018.datum062.root Elkies28.K28Q018.datum063.root Elkies28.K28Q018.datum064.root
    24679 24680 24681
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum062 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum062 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum062 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum063 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum063 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum063 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum064 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum064 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum064 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24681, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137769) =
      [(24679, 2), (24680, 2), (24681, 2)])

/-- Fully split scalar CSR row 137770, above 283097. -/
theorem row_137770 : ordinaryPi (FullData.A.row (137770 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 283097) := ⟨Elkies28.K28Q018.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137770 : Fin 149155) 283097
    Elkies28.K28Q018.datum067.translatedRoot Elkies28.K28Q018.datum068.translatedRoot Elkies28.K28Q018.datum069.translatedRoot
    Elkies28.K28Q018.datum067.exponent Elkies28.K28Q018.datum068.exponent Elkies28.K28Q018.datum069.exponent
    Elkies28.K28Q018.datum067.root Elkies28.K28Q018.datum068.root Elkies28.K28Q018.datum069.root
    24684 24685 24686
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum067 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum067 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum067 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum068 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum068 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum068 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum069 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum069 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum069 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24686, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137770) =
      [(24684, 2), (24685, 2), (24686, 2)])

/-- Fully split scalar CSR row 137771, above 283117. -/
theorem row_137771 : ordinaryPi (FullData.A.row (137771 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 283117) := ⟨Elkies28.K28Q018.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137771 : Fin 149155) 283117
    Elkies28.K28Q018.datum072.translatedRoot Elkies28.K28Q018.datum073.translatedRoot Elkies28.K28Q018.datum074.translatedRoot
    Elkies28.K28Q018.datum072.exponent Elkies28.K28Q018.datum073.exponent Elkies28.K28Q018.datum074.exponent
    Elkies28.K28Q018.datum072.root Elkies28.K28Q018.datum073.root Elkies28.K28Q018.datum074.root
    24689 24690 24691
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum072 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum072 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum072 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum073 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum073 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum073 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum074 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum074 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum074 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24691, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137771) =
      [(24689, 2), (24690, 2), (24691, 2)])

/-- Fully split scalar CSR row 137772, above 283121. -/
theorem row_137772 : ordinaryPi (FullData.A.row (137772 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 283121) := ⟨Elkies28.K28Q018.datum075.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137772 : Fin 149155) 283121
    Elkies28.K28Q018.datum075.translatedRoot Elkies28.K28Q018.datum076.translatedRoot Elkies28.K28Q018.datum077.translatedRoot
    Elkies28.K28Q018.datum075.exponent Elkies28.K28Q018.datum076.exponent Elkies28.K28Q018.datum077.exponent
    Elkies28.K28Q018.datum075.root Elkies28.K28Q018.datum076.root Elkies28.K28Q018.datum077.root
    24692 24693 24694
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum075 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum075 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum075 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum076 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum076 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum076 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24693, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum077 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum077 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum077 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24694, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137772) =
      [(24692, 2), (24693, 2), (24694, 2)])

/-- Fully split scalar CSR row 137773, above 283159. -/
theorem row_137773 : ordinaryPi (FullData.A.row (137773 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 283159) := ⟨Elkies28.K28Q018.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137773 : Fin 149155) 283159
    Elkies28.K28Q018.datum079.translatedRoot Elkies28.K28Q018.datum080.translatedRoot Elkies28.K28Q018.datum081.translatedRoot
    Elkies28.K28Q018.datum079.exponent Elkies28.K28Q018.datum080.exponent Elkies28.K28Q018.datum081.exponent
    Elkies28.K28Q018.datum079.root Elkies28.K28Q018.datum080.root Elkies28.K28Q018.datum081.root
    24696 24697 24698
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum079 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum079 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum079 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum080 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum080 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum080 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum081 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum081 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum081 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24698, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137773) =
      [(24696, 2), (24697, 2), (24698, 2)])

/-- Fully split scalar CSR row 137774, above 283211. -/
theorem row_137774 : ordinaryPi (FullData.A.row (137774 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 283211) := ⟨Elkies28.K28Q018.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137774 : Fin 149155) 283211
    Elkies28.K28Q018.datum084.translatedRoot Elkies28.K28Q018.datum085.translatedRoot Elkies28.K28Q018.datum086.translatedRoot
    Elkies28.K28Q018.datum084.exponent Elkies28.K28Q018.datum085.exponent Elkies28.K28Q018.datum086.exponent
    Elkies28.K28Q018.datum084.root Elkies28.K28Q018.datum085.root Elkies28.K28Q018.datum086.root
    24701 24702 24703
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum084 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum084 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum084 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum085 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum085 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum085 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24702, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum086 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum086 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum086 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24703, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137774) =
      [(24701, 2), (24702, 2), (24703, 2)])

/-- Fully split scalar CSR row 137775, above 283573. -/
theorem row_137775 : ordinaryPi (FullData.A.row (137775 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 283573) := ⟨Elkies28.K28Q018.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137775 : Fin 149155) 283573
    Elkies28.K28Q018.datum099.translatedRoot Elkies28.K28Q018.datum100.translatedRoot Elkies28.K28Q018.datum101.translatedRoot
    Elkies28.K28Q018.datum099.exponent Elkies28.K28Q018.datum100.exponent Elkies28.K28Q018.datum101.exponent
    Elkies28.K28Q018.datum099.root Elkies28.K28Q018.datum100.root Elkies28.K28Q018.datum101.root
    24716 24717 24718
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum099 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum099 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum099 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum100 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum100 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum100 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum101 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum101 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum101 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24718, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137775) =
      [(24716, 2), (24717, 2), (24718, 2)])

/-- Fully split scalar CSR row 137776, above 283583. -/
theorem row_137776 : ordinaryPi (FullData.A.row (137776 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 283583) := ⟨Elkies28.K28Q018.datum102.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137776 : Fin 149155) 283583
    Elkies28.K28Q018.datum102.translatedRoot Elkies28.K28Q018.datum103.translatedRoot Elkies28.K28Q018.datum104.translatedRoot
    Elkies28.K28Q018.datum102.exponent Elkies28.K28Q018.datum103.exponent Elkies28.K28Q018.datum104.exponent
    Elkies28.K28Q018.datum102.root Elkies28.K28Q018.datum103.root Elkies28.K28Q018.datum104.root
    24719 24720 24721
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum102 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum102 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum102 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum103 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum103 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum103 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum104 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum104 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum104 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24721, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137776) =
      [(24719, 2), (24720, 2), (24721, 2)])

/-- Fully split scalar CSR row 137777, above 283637. -/
theorem row_137777 : ordinaryPi (FullData.A.row (137777 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 283637) := ⟨Elkies28.K28Q018.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137777 : Fin 149155) 283637
    Elkies28.K28Q018.datum107.translatedRoot Elkies28.K28Q018.datum108.translatedRoot Elkies28.K28Q018.datum109.translatedRoot
    Elkies28.K28Q018.datum107.exponent Elkies28.K28Q018.datum108.exponent Elkies28.K28Q018.datum109.exponent
    Elkies28.K28Q018.datum107.root Elkies28.K28Q018.datum108.root Elkies28.K28Q018.datum109.root
    24724 24725 24726
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum107 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum107 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum107 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum108 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum108 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum108 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum109 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum109 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum109 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24726, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137777) =
      [(24724, 2), (24725, 2), (24726, 2)])

/-- Fully split scalar CSR row 137778, above 283741. -/
theorem row_137778 : ordinaryPi (FullData.A.row (137778 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 283741) := ⟨Elkies28.K28Q018.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137778 : Fin 149155) 283741
    Elkies28.K28Q018.datum113.translatedRoot Elkies28.K28Q018.datum114.translatedRoot Elkies28.K28Q018.datum115.translatedRoot
    Elkies28.K28Q018.datum113.exponent Elkies28.K28Q018.datum114.exponent Elkies28.K28Q018.datum115.exponent
    Elkies28.K28Q018.datum113.root Elkies28.K28Q018.datum114.root Elkies28.K28Q018.datum115.root
    24730 24731 24732
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum113 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum113 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum113 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24730, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum114 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum114 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum114 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum115 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum115 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum115 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24732, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137778) =
      [(24730, 2), (24731, 2), (24732, 2)])

/-- Fully split scalar CSR row 137779, above 283763. -/
theorem row_137779 : ordinaryPi (FullData.A.row (137779 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 283763) := ⟨Elkies28.K28Q018.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137779 : Fin 149155) 283763
    Elkies28.K28Q018.datum116.translatedRoot Elkies28.K28Q018.datum117.translatedRoot Elkies28.K28Q018.datum118.translatedRoot
    Elkies28.K28Q018.datum116.exponent Elkies28.K28Q018.datum117.exponent Elkies28.K28Q018.datum118.exponent
    Elkies28.K28Q018.datum116.root Elkies28.K28Q018.datum117.root Elkies28.K28Q018.datum118.root
    24733 24734 24735
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum116 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum116 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum116 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum117 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum117 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum117 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum118 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum118 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum118 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24735, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137779) =
      [(24733, 2), (24734, 2), (24735, 2)])

/-- Fully split scalar CSR row 137780, above 283799. -/
theorem row_137780 : ordinaryPi (FullData.A.row (137780 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 283799) := ⟨Elkies28.K28Q018.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137780 : Fin 149155) 283799
    Elkies28.K28Q018.datum119.translatedRoot Elkies28.K28Q018.datum120.translatedRoot Elkies28.K28Q018.datum121.translatedRoot
    Elkies28.K28Q018.datum119.exponent Elkies28.K28Q018.datum120.exponent Elkies28.K28Q018.datum121.exponent
    Elkies28.K28Q018.datum119.root Elkies28.K28Q018.datum120.root Elkies28.K28Q018.datum121.root
    24736 24737 24738
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum119 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum119 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum119 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum120 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum120 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum120 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum121 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum121 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum121 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24738, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137780) =
      [(24736, 2), (24737, 2), (24738, 2)])

/-- Fully split scalar CSR row 137781, above 283837. -/
theorem row_137781 : ordinaryPi (FullData.A.row (137781 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 283837) := ⟨Elkies28.K28Q018.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137781 : Fin 149155) 283837
    Elkies28.K28Q018.datum124.translatedRoot Elkies28.K28Q018.datum125.translatedRoot Elkies28.K28Q018.datum126.translatedRoot
    Elkies28.K28Q018.datum124.exponent Elkies28.K28Q018.datum125.exponent Elkies28.K28Q018.datum126.exponent
    Elkies28.K28Q018.datum124.root Elkies28.K28Q018.datum125.root Elkies28.K28Q018.datum126.root
    24741 24742 24743
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum124 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum124 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum124 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum125 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum125 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum125 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum126 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum126 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum126 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24743, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137781) =
      [(24741, 2), (24742, 2), (24743, 2)])

/-- Fully split scalar CSR row 137782, above 283949. -/
theorem row_137782 : ordinaryPi (FullData.A.row (137782 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 283949) := ⟨Elkies28.K28Q018.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137782 : Fin 149155) 283949
    Elkies28.K28Q018.datum129.translatedRoot Elkies28.K28Q018.datum130.translatedRoot Elkies28.K28Q018.datum131.translatedRoot
    Elkies28.K28Q018.datum129.exponent Elkies28.K28Q018.datum130.exponent Elkies28.K28Q018.datum131.exponent
    Elkies28.K28Q018.datum129.root Elkies28.K28Q018.datum130.root Elkies28.K28Q018.datum131.root
    24746 24747 24748
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum129 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum129 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum129 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum130 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum130 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum130 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum131 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum131 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum131 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24748, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137782) =
      [(24746, 2), (24747, 2), (24748, 2)])

/-- Fully split scalar CSR row 137783, above 283961. -/
theorem row_137783 : ordinaryPi (FullData.A.row (137783 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 283961) := ⟨Elkies28.K28Q018.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137783 : Fin 149155) 283961
    Elkies28.K28Q018.datum133.translatedRoot Elkies28.K28Q018.datum134.translatedRoot Elkies28.K28Q018.datum135.translatedRoot
    Elkies28.K28Q018.datum133.exponent Elkies28.K28Q018.datum134.exponent Elkies28.K28Q018.datum135.exponent
    Elkies28.K28Q018.datum133.root Elkies28.K28Q018.datum134.root Elkies28.K28Q018.datum135.root
    24750 24751 24752
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum133 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum133 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum133 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24750, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum134 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum134 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum134 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum135 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum135 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum135 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24752, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137783) =
      [(24750, 2), (24751, 2), (24752, 2)])

/-- Fully split scalar CSR row 137784, above 283979. -/
theorem row_137784 : ordinaryPi (FullData.A.row (137784 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 283979) := ⟨Elkies28.K28Q018.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137784 : Fin 149155) 283979
    Elkies28.K28Q018.datum136.translatedRoot Elkies28.K28Q018.datum137.translatedRoot Elkies28.K28Q018.datum138.translatedRoot
    Elkies28.K28Q018.datum136.exponent Elkies28.K28Q018.datum137.exponent Elkies28.K28Q018.datum138.exponent
    Elkies28.K28Q018.datum136.root Elkies28.K28Q018.datum137.root Elkies28.K28Q018.datum138.root
    24753 24754 24755
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum136 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum136 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum136 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum137 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum137 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum137 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum138 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum138 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum138 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24755, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137784) =
      [(24753, 2), (24754, 2), (24755, 2)])

/-- Fully split scalar CSR row 137785, above 284003. -/
theorem row_137785 : ordinaryPi (FullData.A.row (137785 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 284003) := ⟨Elkies28.K28Q018.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137785 : Fin 149155) 284003
    Elkies28.K28Q018.datum139.translatedRoot Elkies28.K28Q018.datum140.translatedRoot Elkies28.K28Q018.datum141.translatedRoot
    Elkies28.K28Q018.datum139.exponent Elkies28.K28Q018.datum140.exponent Elkies28.K28Q018.datum141.exponent
    Elkies28.K28Q018.datum139.root Elkies28.K28Q018.datum140.root Elkies28.K28Q018.datum141.root
    24756 24757 24758
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum139 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum139 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum139 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum140 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum140 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum140 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum141 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum141 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum141 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24758, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137785) =
      [(24756, 2), (24757, 2), (24758, 2)])

/-- Fully split scalar CSR row 137786, above 284057. -/
theorem row_137786 : ordinaryPi (FullData.A.row (137786 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 284057) := ⟨Elkies28.K28Q018.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137786 : Fin 149155) 284057
    Elkies28.K28Q018.datum143.translatedRoot Elkies28.K28Q018.datum144.translatedRoot Elkies28.K28Q018.datum145.translatedRoot
    Elkies28.K28Q018.datum143.exponent Elkies28.K28Q018.datum144.exponent Elkies28.K28Q018.datum145.exponent
    Elkies28.K28Q018.datum143.root Elkies28.K28Q018.datum144.root Elkies28.K28Q018.datum145.root
    24760 24761 24762
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum143 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum143 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum143 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24760, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum144 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum144 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum144 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum145 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum145 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum145 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24762, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137786) =
      [(24760, 2), (24761, 2), (24762, 2)])

/-- Fully split scalar CSR row 137787, above 284129. -/
theorem row_137787 : ordinaryPi (FullData.A.row (137787 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 284129) := ⟨Elkies28.K28Q018.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137787 : Fin 149155) 284129
    Elkies28.K28Q018.datum149.translatedRoot Elkies28.K28Q018.datum150.translatedRoot Elkies28.K28Q018.datum151.translatedRoot
    Elkies28.K28Q018.datum149.exponent Elkies28.K28Q018.datum150.exponent Elkies28.K28Q018.datum151.exponent
    Elkies28.K28Q018.datum149.root Elkies28.K28Q018.datum150.root Elkies28.K28Q018.datum151.root
    24766 24767 24768
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum149 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum149 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum149 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum150 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum150 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum150 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24767, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum151 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum151 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum151 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24768, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137787) =
      [(24766, 2), (24767, 2), (24768, 2)])

/-- Fully split scalar CSR row 137788, above 284159. -/
theorem row_137788 : ordinaryPi (FullData.A.row (137788 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 284159) := ⟨Elkies28.K28Q018.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137788 : Fin 149155) 284159
    Elkies28.K28Q018.datum152.translatedRoot Elkies28.K28Q018.datum153.translatedRoot Elkies28.K28Q018.datum154.translatedRoot
    Elkies28.K28Q018.datum152.exponent Elkies28.K28Q018.datum153.exponent Elkies28.K28Q018.datum154.exponent
    Elkies28.K28Q018.datum152.root Elkies28.K28Q018.datum153.root Elkies28.K28Q018.datum154.root
    24769 24770 24771
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum152 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum152 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum152 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum153 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum153 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum153 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum154 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum154 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum154 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24771, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137788) =
      [(24769, 2), (24770, 2), (24771, 2)])

/-- Fully split scalar CSR row 137789, above 284261. -/
theorem row_137789 : ordinaryPi (FullData.A.row (137789 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 284261) := ⟨Elkies28.K28Q018.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137789 : Fin 149155) 284261
    Elkies28.K28Q018.datum162.translatedRoot Elkies28.K28Q018.datum163.translatedRoot Elkies28.K28Q018.datum164.translatedRoot
    Elkies28.K28Q018.datum162.exponent Elkies28.K28Q018.datum163.exponent Elkies28.K28Q018.datum164.exponent
    Elkies28.K28Q018.datum162.root Elkies28.K28Q018.datum163.root Elkies28.K28Q018.datum164.root
    24779 24780 24781
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum162 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum162 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum162 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum163 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum163 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum163 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum164 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum164 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum164 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24781, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137789) =
      [(24779, 2), (24780, 2), (24781, 2)])

/-- Fully split scalar CSR row 137790, above 284269. -/
theorem row_137790 : ordinaryPi (FullData.A.row (137790 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 284269) := ⟨Elkies28.K28Q018.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137790 : Fin 149155) 284269
    Elkies28.K28Q018.datum165.translatedRoot Elkies28.K28Q018.datum166.translatedRoot Elkies28.K28Q018.datum167.translatedRoot
    Elkies28.K28Q018.datum165.exponent Elkies28.K28Q018.datum166.exponent Elkies28.K28Q018.datum167.exponent
    Elkies28.K28Q018.datum165.root Elkies28.K28Q018.datum166.root Elkies28.K28Q018.datum167.root
    24782 24783 24784
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum165 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum165 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum165 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum166 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum166 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum166 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24783, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum167 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum167 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum167 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24784, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137790) =
      [(24782, 2), (24783, 2), (24784, 2)])

/-- Fully split scalar CSR row 137791, above 284311. -/
theorem row_137791 : ordinaryPi (FullData.A.row (137791 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 284311) := ⟨Elkies28.K28Q018.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137791 : Fin 149155) 284311
    Elkies28.K28Q018.datum168.translatedRoot Elkies28.K28Q018.datum169.translatedRoot Elkies28.K28Q018.datum170.translatedRoot
    Elkies28.K28Q018.datum168.exponent Elkies28.K28Q018.datum169.exponent Elkies28.K28Q018.datum170.exponent
    Elkies28.K28Q018.datum168.root Elkies28.K28Q018.datum169.root Elkies28.K28Q018.datum170.root
    24785 24786 24787
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum168 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum168 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum168 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum169 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum169 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum169 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum170 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum170 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum170 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24787, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137791) =
      [(24785, 2), (24786, 2), (24787, 2)])

/-- Fully split scalar CSR row 137792, above 284489. -/
theorem row_137792 : ordinaryPi (FullData.A.row (137792 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 284489) := ⟨Elkies28.K28Q018.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137792 : Fin 149155) 284489
    Elkies28.K28Q018.datum179.translatedRoot Elkies28.K28Q018.datum180.translatedRoot Elkies28.K28Q018.datum181.translatedRoot
    Elkies28.K28Q018.datum179.exponent Elkies28.K28Q018.datum180.exponent Elkies28.K28Q018.datum181.exponent
    Elkies28.K28Q018.datum179.root Elkies28.K28Q018.datum180.root Elkies28.K28Q018.datum181.root
    24796 24797 24798
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum179 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum179 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum179 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum180 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum180 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum180 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum181 ∈ Elkies28.K28C123.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum181 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum181 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24798, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137792) =
      [(24796, 2), (24797, 2), (24798, 2)])

/-- Fully split scalar CSR row 137793, above 284527. -/
theorem row_137793 : ordinaryPi (FullData.A.row (137793 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 284527) := ⟨Elkies28.K28Q018.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137793 : Fin 149155) 284527
    Elkies28.K28Q018.datum184.translatedRoot Elkies28.K28Q018.datum185.translatedRoot Elkies28.K28Q018.datum186.translatedRoot
    Elkies28.K28Q018.datum184.exponent Elkies28.K28Q018.datum185.exponent Elkies28.K28Q018.datum186.exponent
    Elkies28.K28Q018.datum184.root Elkies28.K28Q018.datum185.root Elkies28.K28Q018.datum186.root
    24801 24802 24803
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum184 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum184 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum184 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum185 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum185 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum185 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum186 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum186 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum186 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24803, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137793) =
      [(24801, 2), (24802, 2), (24803, 2)])

/-- Fully split scalar CSR row 137794, above 284561. -/
theorem row_137794 : ordinaryPi (FullData.A.row (137794 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 284561) := ⟨Elkies28.K28Q018.datum189.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137794 : Fin 149155) 284561
    Elkies28.K28Q018.datum189.translatedRoot Elkies28.K28Q018.datum190.translatedRoot Elkies28.K28Q018.datum191.translatedRoot
    Elkies28.K28Q018.datum189.exponent Elkies28.K28Q018.datum190.exponent Elkies28.K28Q018.datum191.exponent
    Elkies28.K28Q018.datum189.root Elkies28.K28Q018.datum190.root Elkies28.K28Q018.datum191.root
    24806 24807 24808
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum189 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum189 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum189 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum190 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum190 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum190 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum191 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum191 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum191 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24808, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137794) =
      [(24806, 2), (24807, 2), (24808, 2)])

/-- Fully split scalar CSR row 137795, above 284587. -/
theorem row_137795 : ordinaryPi (FullData.A.row (137795 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 284587) := ⟨Elkies28.K28Q018.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137795 : Fin 149155) 284587
    Elkies28.K28Q018.datum193.translatedRoot Elkies28.K28Q018.datum194.translatedRoot Elkies28.K28Q018.datum195.translatedRoot
    Elkies28.K28Q018.datum193.exponent Elkies28.K28Q018.datum194.exponent Elkies28.K28Q018.datum195.exponent
    Elkies28.K28Q018.datum193.root Elkies28.K28Q018.datum194.root Elkies28.K28Q018.datum195.root
    24810 24811 24812
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum193 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum193 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum193 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum194 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum194 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum194 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum195 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum195 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum195 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24812, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137795) =
      [(24810, 2), (24811, 2), (24812, 2)])

/-- Fully split scalar CSR row 137796, above 284701. -/
theorem row_137796 : ordinaryPi (FullData.A.row (137796 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 284701) := ⟨Elkies28.K28Q018.datum200.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137796 : Fin 149155) 284701
    Elkies28.K28Q018.datum200.translatedRoot Elkies28.K28Q018.datum201.translatedRoot Elkies28.K28Q018.datum202.translatedRoot
    Elkies28.K28Q018.datum200.exponent Elkies28.K28Q018.datum201.exponent Elkies28.K28Q018.datum202.exponent
    Elkies28.K28Q018.datum200.root Elkies28.K28Q018.datum201.root Elkies28.K28Q018.datum202.root
    24817 24818 24819
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum200 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum200 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum200 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24817, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum201 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum201 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum201 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum202 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum202 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum202 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24819, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137796) =
      [(24817, 2), (24818, 2), (24819, 2)])

/-- Fully split scalar CSR row 137797, above 284707. -/
theorem row_137797 : ordinaryPi (FullData.A.row (137797 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 284707) := ⟨Elkies28.K28Q018.datum203.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137797 : Fin 149155) 284707
    Elkies28.K28Q018.datum203.translatedRoot Elkies28.K28Q018.datum204.translatedRoot Elkies28.K28Q018.datum205.translatedRoot
    Elkies28.K28Q018.datum203.exponent Elkies28.K28Q018.datum204.exponent Elkies28.K28Q018.datum205.exponent
    Elkies28.K28Q018.datum203.root Elkies28.K28Q018.datum204.root Elkies28.K28Q018.datum205.root
    24820 24821 24822
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum203 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum203 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum203 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum204 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum204 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum204 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum205 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum205 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum205 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24822, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137797) =
      [(24820, 2), (24821, 2), (24822, 2)])

/-- Fully split scalar CSR row 137798, above 284777. -/
theorem row_137798 : ordinaryPi (FullData.A.row (137798 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 284777) := ⟨Elkies28.K28Q018.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137798 : Fin 149155) 284777
    Elkies28.K28Q018.datum213.translatedRoot Elkies28.K28Q018.datum214.translatedRoot Elkies28.K28Q018.datum215.translatedRoot
    Elkies28.K28Q018.datum213.exponent Elkies28.K28Q018.datum214.exponent Elkies28.K28Q018.datum215.exponent
    Elkies28.K28Q018.datum213.root Elkies28.K28Q018.datum214.root Elkies28.K28Q018.datum215.root
    24830 24831 24832
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum213 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum213 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum213 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24830, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum214 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum214 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum214 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24831, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum215 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum215 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum215 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24832, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137798) =
      [(24830, 2), (24831, 2), (24832, 2)])

/-- Fully split scalar CSR row 137799, above 284783. -/
theorem row_137799 : ordinaryPi (FullData.A.row (137799 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 284783) := ⟨Elkies28.K28Q018.datum216.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137799 : Fin 149155) 284783
    Elkies28.K28Q018.datum216.translatedRoot Elkies28.K28Q018.datum217.translatedRoot Elkies28.K28Q018.datum218.translatedRoot
    Elkies28.K28Q018.datum216.exponent Elkies28.K28Q018.datum217.exponent Elkies28.K28Q018.datum218.exponent
    Elkies28.K28Q018.datum216.root Elkies28.K28Q018.datum217.root Elkies28.K28Q018.datum218.root
    24833 24834 24835
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum216 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum216 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum216 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum217 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum217 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum217 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum218 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum218 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum218 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24835, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137799) =
      [(24833, 2), (24834, 2), (24835, 2)])

/-- Fully split scalar CSR row 137800, above 284833. -/
theorem row_137800 : ordinaryPi (FullData.A.row (137800 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 284833) := ⟨Elkies28.K28Q018.datum222.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137800 : Fin 149155) 284833
    Elkies28.K28Q018.datum222.translatedRoot Elkies28.K28Q018.datum223.translatedRoot Elkies28.K28Q018.datum224.translatedRoot
    Elkies28.K28Q018.datum222.exponent Elkies28.K28Q018.datum223.exponent Elkies28.K28Q018.datum224.exponent
    Elkies28.K28Q018.datum222.root Elkies28.K28Q018.datum223.root Elkies28.K28Q018.datum224.root
    24839 24840 24841
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum222 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum222 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum222 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum223 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum223 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum223 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum224 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum224 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum224 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24841, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137800) =
      [(24839, 2), (24840, 2), (24841, 2)])

/-- Fully split scalar CSR row 137801, above 285151. -/
theorem row_137801 : ordinaryPi (FullData.A.row (137801 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 285151) := ⟨Elkies28.K28Q018.datum241.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137801 : Fin 149155) 285151
    Elkies28.K28Q018.datum241.translatedRoot Elkies28.K28Q018.datum242.translatedRoot Elkies28.K28Q018.datum243.translatedRoot
    Elkies28.K28Q018.datum241.exponent Elkies28.K28Q018.datum242.exponent Elkies28.K28Q018.datum243.exponent
    Elkies28.K28Q018.datum241.root Elkies28.K28Q018.datum242.root Elkies28.K28Q018.datum243.root
    24858 24859 24860
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum241 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum241 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum241 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum242 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum242 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum242 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum243 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum243 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum243 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24860, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137801) =
      [(24858, 2), (24859, 2), (24860, 2)])

/-- Fully split scalar CSR row 137802, above 285191. -/
theorem row_137802 : ordinaryPi (FullData.A.row (137802 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 285191) := ⟨Elkies28.K28Q018.datum245.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137802 : Fin 149155) 285191
    Elkies28.K28Q018.datum245.translatedRoot Elkies28.K28Q018.datum246.translatedRoot Elkies28.K28Q018.datum247.translatedRoot
    Elkies28.K28Q018.datum245.exponent Elkies28.K28Q018.datum246.exponent Elkies28.K28Q018.datum247.exponent
    Elkies28.K28Q018.datum245.root Elkies28.K28Q018.datum246.root Elkies28.K28Q018.datum247.root
    24862 24863 24864
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum245 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum245 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum245 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum246 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum246 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum246 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum247 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum247 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum247 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24864, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137802) =
      [(24862, 2), (24863, 2), (24864, 2)])

/-- Fully split scalar CSR row 137803, above 285283. -/
theorem row_137803 : ordinaryPi (FullData.A.row (137803 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 285283) := ⟨Elkies28.K28Q018.datum252.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137803 : Fin 149155) 285283
    Elkies28.K28Q018.datum252.translatedRoot Elkies28.K28Q018.datum253.translatedRoot Elkies28.K28Q018.datum254.translatedRoot
    Elkies28.K28Q018.datum252.exponent Elkies28.K28Q018.datum253.exponent Elkies28.K28Q018.datum254.exponent
    Elkies28.K28Q018.datum252.root Elkies28.K28Q018.datum253.root Elkies28.K28Q018.datum254.root
    24869 24870 24871
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum252 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum252 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum252 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24869, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum253 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum253 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum253 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24870, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum254 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum254 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum254 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24871, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137803) =
      [(24869, 2), (24870, 2), (24871, 2)])

/-- Fully split scalar CSR row 137804, above 285457. -/
theorem row_137804 : ordinaryPi (FullData.A.row (137804 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 285457) := ⟨Elkies28.K28Q018.datum262.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137804 : Fin 149155) 285457
    Elkies28.K28Q018.datum262.translatedRoot Elkies28.K28Q018.datum263.translatedRoot Elkies28.K28Q018.datum264.translatedRoot
    Elkies28.K28Q018.datum262.exponent Elkies28.K28Q018.datum263.exponent Elkies28.K28Q018.datum264.exponent
    Elkies28.K28Q018.datum262.root Elkies28.K28Q018.datum263.root Elkies28.K28Q018.datum264.root
    24879 24880 24881
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum262 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum262 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum262 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum263 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum263 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum263 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum264 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum264 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum264 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24881, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137804) =
      [(24879, 2), (24880, 2), (24881, 2)])

/-- Fully split scalar CSR row 137805, above 285497. -/
theorem row_137805 : ordinaryPi (FullData.A.row (137805 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 285497) := ⟨Elkies28.K28Q018.datum267.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137805 : Fin 149155) 285497
    Elkies28.K28Q018.datum267.translatedRoot Elkies28.K28Q018.datum268.translatedRoot Elkies28.K28Q018.datum269.translatedRoot
    Elkies28.K28Q018.datum267.exponent Elkies28.K28Q018.datum268.exponent Elkies28.K28Q018.datum269.exponent
    Elkies28.K28Q018.datum267.root Elkies28.K28Q018.datum268.root Elkies28.K28Q018.datum269.root
    24884 24885 24886
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum267 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum267 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum267 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum268 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum268 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum268 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum269 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum269 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum269 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24886, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137805) =
      [(24884, 2), (24885, 2), (24886, 2)])

/-- Fully split scalar CSR row 137806, above 285611. -/
theorem row_137806 : ordinaryPi (FullData.A.row (137806 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 285611) := ⟨Elkies28.K28Q018.datum275.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137806 : Fin 149155) 285611
    Elkies28.K28Q018.datum275.translatedRoot Elkies28.K28Q018.datum276.translatedRoot Elkies28.K28Q018.datum277.translatedRoot
    Elkies28.K28Q018.datum275.exponent Elkies28.K28Q018.datum276.exponent Elkies28.K28Q018.datum277.exponent
    Elkies28.K28Q018.datum275.root Elkies28.K28Q018.datum276.root Elkies28.K28Q018.datum277.root
    24892 24893 24894
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum275 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum275 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum275 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum276 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum276 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum276 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum277 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum277 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum277 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24894, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137806) =
      [(24892, 2), (24893, 2), (24894, 2)])

/-- Fully split scalar CSR row 137807, above 285631. -/
theorem row_137807 : ordinaryPi (FullData.A.row (137807 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 285631) := ⟨Elkies28.K28Q018.datum280.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137807 : Fin 149155) 285631
    Elkies28.K28Q018.datum280.translatedRoot Elkies28.K28Q018.datum281.translatedRoot Elkies28.K28Q018.datum282.translatedRoot
    Elkies28.K28Q018.datum280.exponent Elkies28.K28Q018.datum281.exponent Elkies28.K28Q018.datum282.exponent
    Elkies28.K28Q018.datum280.root Elkies28.K28Q018.datum281.root Elkies28.K28Q018.datum282.root
    24897 24898 24899
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum280 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum280 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum280 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum281 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum281 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum281 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24898, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum282 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum282 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum282 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24899, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137807) =
      [(24897, 2), (24898, 2), (24899, 2)])

/-- Fully split scalar CSR row 137808, above 285643. -/
theorem row_137808 : ordinaryPi (FullData.A.row (137808 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 285643) := ⟨Elkies28.K28Q018.datum284.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137808 : Fin 149155) 285643
    Elkies28.K28Q018.datum284.translatedRoot Elkies28.K28Q018.datum285.translatedRoot Elkies28.K28Q018.datum286.translatedRoot
    Elkies28.K28Q018.datum284.exponent Elkies28.K28Q018.datum285.exponent Elkies28.K28Q018.datum286.exponent
    Elkies28.K28Q018.datum284.root Elkies28.K28Q018.datum285.root Elkies28.K28Q018.datum286.root
    24901 24902 24903
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum284 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum284 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum284 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24901, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum285 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum285 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum285 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum286 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum286 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum286 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24903, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137808) =
      [(24901, 2), (24902, 2), (24903, 2)])

/-- Fully split scalar CSR row 137809, above 285661. -/
theorem row_137809 : ordinaryPi (FullData.A.row (137809 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 285661) := ⟨Elkies28.K28Q018.datum287.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137809 : Fin 149155) 285661
    Elkies28.K28Q018.datum287.translatedRoot Elkies28.K28Q018.datum288.translatedRoot Elkies28.K28Q018.datum289.translatedRoot
    Elkies28.K28Q018.datum287.exponent Elkies28.K28Q018.datum288.exponent Elkies28.K28Q018.datum289.exponent
    Elkies28.K28Q018.datum287.root Elkies28.K28Q018.datum288.root Elkies28.K28Q018.datum289.root
    24904 24905 24906
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum287 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum287 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum287 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum288 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum288 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum288 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum289 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum289 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum289 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24906, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137809) =
      [(24904, 2), (24905, 2), (24906, 2)])

/-- Fully split scalar CSR row 137810, above 285697. -/
theorem row_137810 : ordinaryPi (FullData.A.row (137810 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 285697) := ⟨Elkies28.K28Q018.datum291.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137810 : Fin 149155) 285697
    Elkies28.K28Q018.datum291.translatedRoot Elkies28.K28Q018.datum292.translatedRoot Elkies28.K28Q018.datum293.translatedRoot
    Elkies28.K28Q018.datum291.exponent Elkies28.K28Q018.datum292.exponent Elkies28.K28Q018.datum293.exponent
    Elkies28.K28Q018.datum291.root Elkies28.K28Q018.datum292.root Elkies28.K28Q018.datum293.root
    24908 24909 24910
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum291 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum291 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum291 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24908, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum292 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum292 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum292 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum293 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum293 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum293 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24910, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137810) =
      [(24908, 2), (24909, 2), (24910, 2)])

/-- Fully split scalar CSR row 137811, above 285763. -/
theorem row_137811 : ordinaryPi (FullData.A.row (137811 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 285763) := ⟨Elkies28.K28Q018.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137811 : Fin 149155) 285763
    Elkies28.K28Q018.datum298.translatedRoot Elkies28.K28Q018.datum299.translatedRoot Elkies28.K28Q018.datum300.translatedRoot
    Elkies28.K28Q018.datum298.exponent Elkies28.K28Q018.datum299.exponent Elkies28.K28Q018.datum300.exponent
    Elkies28.K28Q018.datum298.root Elkies28.K28Q018.datum299.root Elkies28.K28Q018.datum300.root
    24915 24916 24917
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum298 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum298 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum298 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24915, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum299 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum299 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum299 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24916, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum300 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum300 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum300 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24917, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137811) =
      [(24915, 2), (24916, 2), (24917, 2)])

/-- Fully split scalar CSR row 137812, above 285839. -/
theorem row_137812 : ordinaryPi (FullData.A.row (137812 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 285839) := ⟨Elkies28.K28Q018.datum305.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137812 : Fin 149155) 285839
    Elkies28.K28Q018.datum305.translatedRoot Elkies28.K28Q018.datum306.translatedRoot Elkies28.K28Q018.datum307.translatedRoot
    Elkies28.K28Q018.datum305.exponent Elkies28.K28Q018.datum306.exponent Elkies28.K28Q018.datum307.exponent
    Elkies28.K28Q018.datum305.root Elkies28.K28Q018.datum306.root Elkies28.K28Q018.datum307.root
    24922 24923 24924
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum305 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum305 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum305 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum306 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum306 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum306 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum307 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum307 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum307 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24924, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137812) =
      [(24922, 2), (24923, 2), (24924, 2)])

/-- Fully split scalar CSR row 137813, above 285977. -/
theorem row_137813 : ordinaryPi (FullData.A.row (137813 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 285977) := ⟨Elkies28.K28Q018.datum309.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137813 : Fin 149155) 285977
    Elkies28.K28Q018.datum309.translatedRoot Elkies28.K28Q018.datum310.translatedRoot Elkies28.K28Q018.datum311.translatedRoot
    Elkies28.K28Q018.datum309.exponent Elkies28.K28Q018.datum310.exponent Elkies28.K28Q018.datum311.exponent
    Elkies28.K28Q018.datum309.root Elkies28.K28Q018.datum310.root Elkies28.K28Q018.datum311.root
    24926 24927 24928
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum309 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum309 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum309 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24926, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum310 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum310 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum310 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum311 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum311 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum311 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24928, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137813) =
      [(24926, 2), (24927, 2), (24928, 2)])

/-- Fully split scalar CSR row 137814, above 285997. -/
theorem row_137814 : ordinaryPi (FullData.A.row (137814 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 285997) := ⟨Elkies28.K28Q018.datum314.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137814 : Fin 149155) 285997
    Elkies28.K28Q018.datum314.translatedRoot Elkies28.K28Q018.datum315.translatedRoot Elkies28.K28Q018.datum316.translatedRoot
    Elkies28.K28Q018.datum314.exponent Elkies28.K28Q018.datum315.exponent Elkies28.K28Q018.datum316.exponent
    Elkies28.K28Q018.datum314.root Elkies28.K28Q018.datum315.root Elkies28.K28Q018.datum316.root
    24931 24932 24933
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum314 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum314 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum314 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum315 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum315 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum315 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24932, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum316 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum316 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum316 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24933, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137814) =
      [(24931, 2), (24932, 2), (24933, 2)])

/-- Fully split scalar CSR row 137815, above 286049. -/
theorem row_137815 : ordinaryPi (FullData.A.row (137815 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 286049) := ⟨Elkies28.K28Q018.datum319.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137815 : Fin 149155) 286049
    Elkies28.K28Q018.datum319.translatedRoot Elkies28.K28Q018.datum320.translatedRoot Elkies28.K28Q018.datum321.translatedRoot
    Elkies28.K28Q018.datum319.exponent Elkies28.K28Q018.datum320.exponent Elkies28.K28Q018.datum321.exponent
    Elkies28.K28Q018.datum319.root Elkies28.K28Q018.datum320.root Elkies28.K28Q018.datum321.root
    24936 24937 24938
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum319 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum319 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum319 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24936, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum320 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum320 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum320 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum321 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum321 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum321 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24938, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137815) =
      [(24936, 2), (24937, 2), (24938, 2)])

/-- Fully split scalar CSR row 137816, above 286063. -/
theorem row_137816 : ordinaryPi (FullData.A.row (137816 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 286063) := ⟨Elkies28.K28Q018.datum322.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137816 : Fin 149155) 286063
    Elkies28.K28Q018.datum322.translatedRoot Elkies28.K28Q018.datum323.translatedRoot Elkies28.K28Q018.datum324.translatedRoot
    Elkies28.K28Q018.datum322.exponent Elkies28.K28Q018.datum323.exponent Elkies28.K28Q018.datum324.exponent
    Elkies28.K28Q018.datum322.root Elkies28.K28Q018.datum323.root Elkies28.K28Q018.datum324.root
    24939 24940 24941
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum322 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum322 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum322 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum323 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum323 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum323 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum324 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum324 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum324 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24941, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137816) =
      [(24939, 2), (24940, 2), (24941, 2)])

/-- Fully split scalar CSR row 137817, above 286243. -/
theorem row_137817 : ordinaryPi (FullData.A.row (137817 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 286243) := ⟨Elkies28.K28Q018.datum329.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137817 : Fin 149155) 286243
    Elkies28.K28Q018.datum329.translatedRoot Elkies28.K28Q018.datum330.translatedRoot Elkies28.K28Q018.datum331.translatedRoot
    Elkies28.K28Q018.datum329.exponent Elkies28.K28Q018.datum330.exponent Elkies28.K28Q018.datum331.exponent
    Elkies28.K28Q018.datum329.root Elkies28.K28Q018.datum330.root Elkies28.K28Q018.datum331.root
    24946 24947 24948
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum329 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum329 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum329 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum330 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum330 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum330 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24947, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum331 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum331 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum331 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24948, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137817) =
      [(24946, 2), (24947, 2), (24948, 2)])

/-- Fully split scalar CSR row 137818, above 286289. -/
theorem row_137818 : ordinaryPi (FullData.A.row (137818 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 286289) := ⟨Elkies28.K28Q018.datum332.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137818 : Fin 149155) 286289
    Elkies28.K28Q018.datum332.translatedRoot Elkies28.K28Q018.datum333.translatedRoot Elkies28.K28Q018.datum334.translatedRoot
    Elkies28.K28Q018.datum332.exponent Elkies28.K28Q018.datum333.exponent Elkies28.K28Q018.datum334.exponent
    Elkies28.K28Q018.datum332.root Elkies28.K28Q018.datum333.root Elkies28.K28Q018.datum334.root
    24949 24950 24951
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum332 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum332 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum332 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum333 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum333 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum333 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum334 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum334 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum334 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24951, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137818) =
      [(24949, 2), (24950, 2), (24951, 2)])

/-- Fully split scalar CSR row 137819, above 286421. -/
theorem row_137819 : ordinaryPi (FullData.A.row (137819 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 286421) := ⟨Elkies28.K28Q018.datum342.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137819 : Fin 149155) 286421
    Elkies28.K28Q018.datum342.translatedRoot Elkies28.K28Q018.datum343.translatedRoot Elkies28.K28Q018.datum344.translatedRoot
    Elkies28.K28Q018.datum342.exponent Elkies28.K28Q018.datum343.exponent Elkies28.K28Q018.datum344.exponent
    Elkies28.K28Q018.datum342.root Elkies28.K28Q018.datum343.root Elkies28.K28Q018.datum344.root
    24959 24960 24961
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum342 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum342 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum342 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum343 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum343 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum343 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum344 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum344 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum344 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24961, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137819) =
      [(24959, 2), (24960, 2), (24961, 2)])

/-- Fully split scalar CSR row 137820, above 286427. -/
theorem row_137820 : ordinaryPi (FullData.A.row (137820 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 286427) := ⟨Elkies28.K28Q018.datum345.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137820 : Fin 149155) 286427
    Elkies28.K28Q018.datum345.translatedRoot Elkies28.K28Q018.datum346.translatedRoot Elkies28.K28Q018.datum347.translatedRoot
    Elkies28.K28Q018.datum345.exponent Elkies28.K28Q018.datum346.exponent Elkies28.K28Q018.datum347.exponent
    Elkies28.K28Q018.datum345.root Elkies28.K28Q018.datum346.root Elkies28.K28Q018.datum347.root
    24962 24963 24964
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum345 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum345 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum345 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum346 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum346 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum346 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum347 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum347 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum347 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24964, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137820) =
      [(24962, 2), (24963, 2), (24964, 2)])

/-- Fully split scalar CSR row 137821, above 286493. -/
theorem row_137821 : ordinaryPi (FullData.A.row (137821 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 286493) := ⟨Elkies28.K28Q018.datum351.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137821 : Fin 149155) 286493
    Elkies28.K28Q018.datum351.translatedRoot Elkies28.K28Q018.datum352.translatedRoot Elkies28.K28Q018.datum353.translatedRoot
    Elkies28.K28Q018.datum351.exponent Elkies28.K28Q018.datum352.exponent Elkies28.K28Q018.datum353.exponent
    Elkies28.K28Q018.datum351.root Elkies28.K28Q018.datum352.root Elkies28.K28Q018.datum353.root
    24968 24969 24970
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum351 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum351 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum351 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24968, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum352 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum352 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum352 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum353 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum353 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum353 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24970, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137821) =
      [(24968, 2), (24969, 2), (24970, 2)])

/-- Fully split scalar CSR row 137822, above 286619. -/
theorem row_137822 : ordinaryPi (FullData.A.row (137822 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 286619) := ⟨Elkies28.K28Q018.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137822 : Fin 149155) 286619
    Elkies28.K28Q018.datum362.translatedRoot Elkies28.K28Q018.datum363.translatedRoot Elkies28.K28Q018.datum364.translatedRoot
    Elkies28.K28Q018.datum362.exponent Elkies28.K28Q018.datum363.exponent Elkies28.K28Q018.datum364.exponent
    Elkies28.K28Q018.datum362.root Elkies28.K28Q018.datum363.root Elkies28.K28Q018.datum364.root
    24979 24980 24981
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum362 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum362 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum362 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum363 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum363 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum363 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum364 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum364 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum364 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24981, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137822) =
      [(24979, 2), (24980, 2), (24981, 2)])

/-- Fully split scalar CSR row 137823, above 286673. -/
theorem row_137823 : ordinaryPi (FullData.A.row (137823 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 286673) := ⟨Elkies28.K28Q018.datum367.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137823 : Fin 149155) 286673
    Elkies28.K28Q018.datum367.translatedRoot Elkies28.K28Q018.datum368.translatedRoot Elkies28.K28Q018.datum369.translatedRoot
    Elkies28.K28Q018.datum367.exponent Elkies28.K28Q018.datum368.exponent Elkies28.K28Q018.datum369.exponent
    Elkies28.K28Q018.datum367.root Elkies28.K28Q018.datum368.root Elkies28.K28Q018.datum369.root
    24984 24985 24986
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum367 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum367 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum367 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum368 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum368 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum368 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum369 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum369 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum369 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24986, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137823) =
      [(24984, 2), (24985, 2), (24986, 2)])

/-- Fully split scalar CSR row 137824, above 286697. -/
theorem row_137824 : ordinaryPi (FullData.A.row (137824 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 286697) := ⟨Elkies28.K28Q018.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137824 : Fin 149155) 286697
    Elkies28.K28Q018.datum371.translatedRoot Elkies28.K28Q018.datum372.translatedRoot Elkies28.K28Q018.datum373.translatedRoot
    Elkies28.K28Q018.datum371.exponent Elkies28.K28Q018.datum372.exponent Elkies28.K28Q018.datum373.exponent
    Elkies28.K28Q018.datum371.root Elkies28.K28Q018.datum372.root Elkies28.K28Q018.datum373.root
    24988 24989 24990
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum371 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum371 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum371 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum372 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum372 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum372 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24989, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum373 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum373 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum373 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24990, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137824) =
      [(24988, 2), (24989, 2), (24990, 2)])

/-- Fully split scalar CSR row 137825, above 286733. -/
theorem row_137825 : ordinaryPi (FullData.A.row (137825 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 286733) := ⟨Elkies28.K28Q018.datum375.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137825 : Fin 149155) 286733
    Elkies28.K28Q018.datum375.translatedRoot Elkies28.K28Q018.datum376.translatedRoot Elkies28.K28Q018.datum377.translatedRoot
    Elkies28.K28Q018.datum375.exponent Elkies28.K28Q018.datum376.exponent Elkies28.K28Q018.datum377.exponent
    Elkies28.K28Q018.datum375.root Elkies28.K28Q018.datum376.root Elkies28.K28Q018.datum377.root
    24992 24993 24994
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum375 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum375 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum375 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum376 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum376 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum376 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum377 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum377 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum377 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24994, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137825) =
      [(24992, 2), (24993, 2), (24994, 2)])

/-- Fully split scalar CSR row 137826, above 286789. -/
theorem row_137826 : ordinaryPi (FullData.A.row (137826 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 286789) := ⟨Elkies28.K28Q018.datum381.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137826 : Fin 149155) 286789
    Elkies28.K28Q018.datum381.translatedRoot Elkies28.K28Q018.datum382.translatedRoot Elkies28.K28Q018.datum383.translatedRoot
    Elkies28.K28Q018.datum381.exponent Elkies28.K28Q018.datum382.exponent Elkies28.K28Q018.datum383.exponent
    Elkies28.K28Q018.datum381.root Elkies28.K28Q018.datum382.root Elkies28.K28Q018.datum383.root
    24998 24999 25000
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum381 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum381 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum381 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum382 ∈ Elkies28.K28C124.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum382 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum382 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨24999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum383 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum383 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum383 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25000, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137826) =
      [(24998, 2), (24999, 2), (25000, 2)])

/-- Fully split scalar CSR row 137827, above 287057. -/
theorem row_137827 : ordinaryPi (FullData.A.row (137827 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 287057) := ⟨Elkies28.K28Q018.datum390.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137827 : Fin 149155) 287057
    Elkies28.K28Q018.datum390.translatedRoot Elkies28.K28Q018.datum391.translatedRoot Elkies28.K28Q018.datum392.translatedRoot
    Elkies28.K28Q018.datum390.exponent Elkies28.K28Q018.datum391.exponent Elkies28.K28Q018.datum392.exponent
    Elkies28.K28Q018.datum390.root Elkies28.K28Q018.datum391.root Elkies28.K28Q018.datum392.root
    25007 25008 25009
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum390 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum390 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum390 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum391 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum391 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum391 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25008, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum392 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum392 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum392 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25009, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137827) =
      [(25007, 2), (25008, 2), (25009, 2)])

/-- Fully split scalar CSR row 137828, above 287087. -/
theorem row_137828 : ordinaryPi (FullData.A.row (137828 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 287087) := ⟨Elkies28.K28Q018.datum394.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137828 : Fin 149155) 287087
    Elkies28.K28Q018.datum394.translatedRoot Elkies28.K28Q018.datum395.translatedRoot Elkies28.K28Q018.datum396.translatedRoot
    Elkies28.K28Q018.datum394.exponent Elkies28.K28Q018.datum395.exponent Elkies28.K28Q018.datum396.exponent
    Elkies28.K28Q018.datum394.root Elkies28.K28Q018.datum395.root Elkies28.K28Q018.datum396.root
    25011 25012 25013
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum394 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum394 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum394 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum395 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum395 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum395 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum396 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum396 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum396 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25013, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137828) =
      [(25011, 2), (25012, 2), (25013, 2)])

/-- Fully split scalar CSR row 137829, above 287099. -/
theorem row_137829 : ordinaryPi (FullData.A.row (137829 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 287099) := ⟨Elkies28.K28Q018.datum398.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137829 : Fin 149155) 287099
    Elkies28.K28Q018.datum398.translatedRoot Elkies28.K28Q018.datum399.translatedRoot Elkies28.K28Q019.datum000.translatedRoot
    Elkies28.K28Q018.datum398.exponent Elkies28.K28Q018.datum399.exponent Elkies28.K28Q019.datum000.exponent
    Elkies28.K28Q018.datum398.root Elkies28.K28Q018.datum399.root Elkies28.K28Q019.datum000.root
    25015 25016 25017
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum398 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum398 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum398 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25015, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum399 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum399 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum399 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25016, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum000 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum000 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum000 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25017, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137829) =
      [(25015, 2), (25016, 2), (25017, 2)])

/-- Fully split scalar CSR row 137830, above 287191. -/
theorem row_137830 : ordinaryPi (FullData.A.row (137830 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 287191) := ⟨Elkies28.K28Q019.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137830 : Fin 149155) 287191
    Elkies28.K28Q019.datum006.translatedRoot Elkies28.K28Q019.datum007.translatedRoot Elkies28.K28Q019.datum008.translatedRoot
    Elkies28.K28Q019.datum006.exponent Elkies28.K28Q019.datum007.exponent Elkies28.K28Q019.datum008.exponent
    Elkies28.K28Q019.datum006.root Elkies28.K28Q019.datum007.root Elkies28.K28Q019.datum008.root
    25023 25024 25025
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum006 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum006 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum006 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum007 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum007 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum007 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum008 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum008 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum008 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25025, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137830) =
      [(25023, 2), (25024, 2), (25025, 2)])

/-- Fully split scalar CSR row 137831, above 287257. -/
theorem row_137831 : ordinaryPi (FullData.A.row (137831 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 287257) := ⟨Elkies28.K28Q019.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137831 : Fin 149155) 287257
    Elkies28.K28Q019.datum012.translatedRoot Elkies28.K28Q019.datum013.translatedRoot Elkies28.K28Q019.datum014.translatedRoot
    Elkies28.K28Q019.datum012.exponent Elkies28.K28Q019.datum013.exponent Elkies28.K28Q019.datum014.exponent
    Elkies28.K28Q019.datum012.root Elkies28.K28Q019.datum013.root Elkies28.K28Q019.datum014.root
    25029 25030 25031
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum012 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum012 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum012 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25029, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum013 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum013 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum013 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25030, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum014 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum014 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum014 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25031, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137831) =
      [(25029, 2), (25030, 2), (25031, 2)])

/-- Fully split scalar CSR row 137832, above 287269. -/
theorem row_137832 : ordinaryPi (FullData.A.row (137832 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 287269) := ⟨Elkies28.K28Q019.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137832 : Fin 149155) 287269
    Elkies28.K28Q019.datum015.translatedRoot Elkies28.K28Q019.datum016.translatedRoot Elkies28.K28Q019.datum017.translatedRoot
    Elkies28.K28Q019.datum015.exponent Elkies28.K28Q019.datum016.exponent Elkies28.K28Q019.datum017.exponent
    Elkies28.K28Q019.datum015.root Elkies28.K28Q019.datum016.root Elkies28.K28Q019.datum017.root
    25032 25033 25034
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum015 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum015 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum015 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum016 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum016 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum016 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum017 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum017 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum017 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25034, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137832) =
      [(25032, 2), (25033, 2), (25034, 2)])

/-- Fully split scalar CSR row 137833, above 287291. -/
theorem row_137833 : ordinaryPi (FullData.A.row (137833 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 287291) := ⟨Elkies28.K28Q019.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137833 : Fin 149155) 287291
    Elkies28.K28Q019.datum019.translatedRoot Elkies28.K28Q019.datum020.translatedRoot Elkies28.K28Q019.datum021.translatedRoot
    Elkies28.K28Q019.datum019.exponent Elkies28.K28Q019.datum020.exponent Elkies28.K28Q019.datum021.exponent
    Elkies28.K28Q019.datum019.root Elkies28.K28Q019.datum020.root Elkies28.K28Q019.datum021.root
    25036 25037 25038
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum019 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum019 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum019 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25036, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum020 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum020 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum020 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum021 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum021 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum021 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25038, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137833) =
      [(25036, 2), (25037, 2), (25038, 2)])

/-- Fully split scalar CSR row 137834, above 287387. -/
theorem row_137834 : ordinaryPi (FullData.A.row (137834 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 287387) := ⟨Elkies28.K28Q019.datum027.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137834 : Fin 149155) 287387
    Elkies28.K28Q019.datum027.translatedRoot Elkies28.K28Q019.datum028.translatedRoot Elkies28.K28Q019.datum029.translatedRoot
    Elkies28.K28Q019.datum027.exponent Elkies28.K28Q019.datum028.exponent Elkies28.K28Q019.datum029.exponent
    Elkies28.K28Q019.datum027.root Elkies28.K28Q019.datum028.root Elkies28.K28Q019.datum029.root
    25044 25045 25046
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum027 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum027 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum027 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum028 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum028 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum028 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum029 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum029 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum029 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25046, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137834) =
      [(25044, 2), (25045, 2), (25046, 2)])

/-- Fully split scalar CSR row 137835, above 287437. -/
theorem row_137835 : ordinaryPi (FullData.A.row (137835 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 287437) := ⟨Elkies28.K28Q019.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137835 : Fin 149155) 287437
    Elkies28.K28Q019.datum031.translatedRoot Elkies28.K28Q019.datum032.translatedRoot Elkies28.K28Q019.datum033.translatedRoot
    Elkies28.K28Q019.datum031.exponent Elkies28.K28Q019.datum032.exponent Elkies28.K28Q019.datum033.exponent
    Elkies28.K28Q019.datum031.root Elkies28.K28Q019.datum032.root Elkies28.K28Q019.datum033.root
    25048 25049 25050
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum031 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum031 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum031 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum032 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum032 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum033 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum033 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum033 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25050, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137835) =
      [(25048, 2), (25049, 2), (25050, 2)])

/-- Fully split scalar CSR row 137836, above 287629. -/
theorem row_137836 : ordinaryPi (FullData.A.row (137836 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 287629) := ⟨Elkies28.K28Q019.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137836 : Fin 149155) 287629
    Elkies28.K28Q019.datum039.translatedRoot Elkies28.K28Q019.datum040.translatedRoot Elkies28.K28Q019.datum041.translatedRoot
    Elkies28.K28Q019.datum039.exponent Elkies28.K28Q019.datum040.exponent Elkies28.K28Q019.datum041.exponent
    Elkies28.K28Q019.datum039.root Elkies28.K28Q019.datum040.root Elkies28.K28Q019.datum041.root
    25056 25057 25058
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum039 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum039 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum039 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum040 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum040 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum040 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum041 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum041 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum041 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25058, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137836) =
      [(25056, 2), (25057, 2), (25058, 2)])

/-- Fully split scalar CSR row 137837, above 287669. -/
theorem row_137837 : ordinaryPi (FullData.A.row (137837 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 287669) := ⟨Elkies28.K28Q019.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137837 : Fin 149155) 287669
    Elkies28.K28Q019.datum042.translatedRoot Elkies28.K28Q019.datum043.translatedRoot Elkies28.K28Q019.datum044.translatedRoot
    Elkies28.K28Q019.datum042.exponent Elkies28.K28Q019.datum043.exponent Elkies28.K28Q019.datum044.exponent
    Elkies28.K28Q019.datum042.root Elkies28.K28Q019.datum043.root Elkies28.K28Q019.datum044.root
    25059 25060 25061
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum042 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum042 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum042 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum043 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum043 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum043 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25060, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum044 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum044 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum044 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25061, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137837) =
      [(25059, 2), (25060, 2), (25061, 2)])

/-- Fully split scalar CSR row 137838, above 287851. -/
theorem row_137838 : ordinaryPi (FullData.A.row (137838 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 287851) := ⟨Elkies28.K28Q019.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137838 : Fin 149155) 287851
    Elkies28.K28Q019.datum053.translatedRoot Elkies28.K28Q019.datum054.translatedRoot Elkies28.K28Q019.datum055.translatedRoot
    Elkies28.K28Q019.datum053.exponent Elkies28.K28Q019.datum054.exponent Elkies28.K28Q019.datum055.exponent
    Elkies28.K28Q019.datum053.root Elkies28.K28Q019.datum054.root Elkies28.K28Q019.datum055.root
    25070 25071 25072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum053 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum053 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum053 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum054 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum054 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum054 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum055 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum055 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum055 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137838) =
      [(25070, 2), (25071, 2), (25072, 2)])

/-- Fully split scalar CSR row 137839, above 288109. -/
theorem row_137839 : ordinaryPi (FullData.A.row (137839 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 288109) := ⟨Elkies28.K28Q019.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137839 : Fin 149155) 288109
    Elkies28.K28Q019.datum066.translatedRoot Elkies28.K28Q019.datum067.translatedRoot Elkies28.K28Q019.datum068.translatedRoot
    Elkies28.K28Q019.datum066.exponent Elkies28.K28Q019.datum067.exponent Elkies28.K28Q019.datum068.exponent
    Elkies28.K28Q019.datum066.root Elkies28.K28Q019.datum067.root Elkies28.K28Q019.datum068.root
    25083 25084 25085
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum066 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum066 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum066 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum067 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum067 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum067 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum068 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum068 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum068 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25085, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137839) =
      [(25083, 2), (25084, 2), (25085, 2)])

/-- Fully split scalar CSR row 137840, above 288137. -/
theorem row_137840 : ordinaryPi (FullData.A.row (137840 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 288137) := ⟨Elkies28.K28Q019.datum069.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137840 : Fin 149155) 288137
    Elkies28.K28Q019.datum069.translatedRoot Elkies28.K28Q019.datum070.translatedRoot Elkies28.K28Q019.datum071.translatedRoot
    Elkies28.K28Q019.datum069.exponent Elkies28.K28Q019.datum070.exponent Elkies28.K28Q019.datum071.exponent
    Elkies28.K28Q019.datum069.root Elkies28.K28Q019.datum070.root Elkies28.K28Q019.datum071.root
    25086 25087 25088
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum069 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum069 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum069 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum070 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum070 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum070 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum071 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum071 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum071 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25088, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137840) =
      [(25086, 2), (25087, 2), (25088, 2)])

/-- Fully split scalar CSR row 137841, above 288191. -/
theorem row_137841 : ordinaryPi (FullData.A.row (137841 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 288191) := ⟨Elkies28.K28Q019.datum074.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137841 : Fin 149155) 288191
    Elkies28.K28Q019.datum074.translatedRoot Elkies28.K28Q019.datum075.translatedRoot Elkies28.K28Q019.datum076.translatedRoot
    Elkies28.K28Q019.datum074.exponent Elkies28.K28Q019.datum075.exponent Elkies28.K28Q019.datum076.exponent
    Elkies28.K28Q019.datum074.root Elkies28.K28Q019.datum075.root Elkies28.K28Q019.datum076.root
    25091 25092 25093
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum074 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum074 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum074 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum075 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum075 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum075 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25092, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum076 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum076 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum076 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25093, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137841) =
      [(25091, 2), (25092, 2), (25093, 2)])

/-- Fully split scalar CSR row 137842, above 288257. -/
theorem row_137842 : ordinaryPi (FullData.A.row (137842 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 288257) := ⟨Elkies28.K28Q019.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137842 : Fin 149155) 288257
    Elkies28.K28Q019.datum081.translatedRoot Elkies28.K28Q019.datum082.translatedRoot Elkies28.K28Q019.datum083.translatedRoot
    Elkies28.K28Q019.datum081.exponent Elkies28.K28Q019.datum082.exponent Elkies28.K28Q019.datum083.exponent
    Elkies28.K28Q019.datum081.root Elkies28.K28Q019.datum082.root Elkies28.K28Q019.datum083.root
    25098 25099 25100
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum081 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum081 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum081 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum082 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum082 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum082 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum083 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum083 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum083 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25100, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137842) =
      [(25098, 2), (25099, 2), (25100, 2)])

/-- Fully split scalar CSR row 137843, above 288307. -/
theorem row_137843 : ordinaryPi (FullData.A.row (137843 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 288307) := ⟨Elkies28.K28Q019.datum086.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137843 : Fin 149155) 288307
    Elkies28.K28Q019.datum086.translatedRoot Elkies28.K28Q019.datum087.translatedRoot Elkies28.K28Q019.datum088.translatedRoot
    Elkies28.K28Q019.datum086.exponent Elkies28.K28Q019.datum087.exponent Elkies28.K28Q019.datum088.exponent
    Elkies28.K28Q019.datum086.root Elkies28.K28Q019.datum087.root Elkies28.K28Q019.datum088.root
    25103 25104 25105
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum086 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum086 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum086 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum087 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum087 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum087 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum088 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum088 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum088 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25105, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137843) =
      [(25103, 2), (25104, 2), (25105, 2)])

/-- Fully split scalar CSR row 137844, above 288313. -/
theorem row_137844 : ordinaryPi (FullData.A.row (137844 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 288313) := ⟨Elkies28.K28Q019.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137844 : Fin 149155) 288313
    Elkies28.K28Q019.datum089.translatedRoot Elkies28.K28Q019.datum090.translatedRoot Elkies28.K28Q019.datum091.translatedRoot
    Elkies28.K28Q019.datum089.exponent Elkies28.K28Q019.datum090.exponent Elkies28.K28Q019.datum091.exponent
    Elkies28.K28Q019.datum089.root Elkies28.K28Q019.datum090.root Elkies28.K28Q019.datum091.root
    25106 25107 25108
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum089 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum089 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum089 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum090 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum090 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum090 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum091 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum091 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum091 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25108, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137844) =
      [(25106, 2), (25107, 2), (25108, 2)])

/-- Fully split scalar CSR row 137845, above 288349. -/
theorem row_137845 : ordinaryPi (FullData.A.row (137845 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 288349) := ⟨Elkies28.K28Q019.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137845 : Fin 149155) 288349
    Elkies28.K28Q019.datum092.translatedRoot Elkies28.K28Q019.datum093.translatedRoot Elkies28.K28Q019.datum094.translatedRoot
    Elkies28.K28Q019.datum092.exponent Elkies28.K28Q019.datum093.exponent Elkies28.K28Q019.datum094.exponent
    Elkies28.K28Q019.datum092.root Elkies28.K28Q019.datum093.root Elkies28.K28Q019.datum094.root
    25109 25110 25111
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum092 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum092 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum092 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum093 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum093 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum093 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum094 ∈ Elkies28.K28C125.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum094 ∈ Elkies28.K28T00N015.rawData := by
        rw [Elkies28.K28T00N015.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum094 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨25111, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137845) =
      [(25109, 2), (25110, 2), (25111, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
