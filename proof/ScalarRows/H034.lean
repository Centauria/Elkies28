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
/-- Fully split scalar CSR row 137046, above 228457. -/
theorem row_137046 : ordinaryPi (FullData.A.row (137046 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 228457) := ⟨Elkies28.K28Q007.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137046 : Fin 149155) 228457
    Elkies28.K28Q007.datum096.translatedRoot Elkies28.K28Q007.datum097.translatedRoot Elkies28.K28Q007.datum098.translatedRoot
    Elkies28.K28Q007.datum096.exponent Elkies28.K28Q007.datum097.exponent Elkies28.K28Q007.datum098.exponent
    Elkies28.K28Q007.datum096.root Elkies28.K28Q007.datum097.root Elkies28.K28Q007.datum098.root
    20313 20314 20315
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum096 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum096 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum096 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum097 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum097 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum097 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum098 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum098 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum098 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20315, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137046) =
      [(20313, 2), (20314, 2), (20315, 2)])

/-- Fully split scalar CSR row 137047, above 228521. -/
theorem row_137047 : ordinaryPi (FullData.A.row (137047 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 228521) := ⟨Elkies28.K28Q007.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137047 : Fin 149155) 228521
    Elkies28.K28Q007.datum100.translatedRoot Elkies28.K28Q007.datum101.translatedRoot Elkies28.K28Q007.datum102.translatedRoot
    Elkies28.K28Q007.datum100.exponent Elkies28.K28Q007.datum101.exponent Elkies28.K28Q007.datum102.exponent
    Elkies28.K28Q007.datum100.root Elkies28.K28Q007.datum101.root Elkies28.K28Q007.datum102.root
    20317 20318 20319
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum100 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum100 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum100 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20317, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum101 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum101 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum101 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum102 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum102 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum102 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20319, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137047) =
      [(20317, 2), (20318, 2), (20319, 2)])

/-- Fully split scalar CSR row 137048, above 228619. -/
theorem row_137048 : ordinaryPi (FullData.A.row (137048 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 228619) := ⟨Elkies28.K28Q007.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137048 : Fin 149155) 228619
    Elkies28.K28Q007.datum109.translatedRoot Elkies28.K28Q007.datum110.translatedRoot Elkies28.K28Q007.datum111.translatedRoot
    Elkies28.K28Q007.datum109.exponent Elkies28.K28Q007.datum110.exponent Elkies28.K28Q007.datum111.exponent
    Elkies28.K28Q007.datum109.root Elkies28.K28Q007.datum110.root Elkies28.K28Q007.datum111.root
    20326 20327 20328
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum109 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum109 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum109 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum110 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum110 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum110 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum111 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum111 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum111 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20328, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137048) =
      [(20326, 2), (20327, 2), (20328, 2)])

/-- Fully split scalar CSR row 137049, above 228677. -/
theorem row_137049 : ordinaryPi (FullData.A.row (137049 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 228677) := ⟨Elkies28.K28Q007.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137049 : Fin 149155) 228677
    Elkies28.K28Q007.datum112.translatedRoot Elkies28.K28Q007.datum113.translatedRoot Elkies28.K28Q007.datum114.translatedRoot
    Elkies28.K28Q007.datum112.exponent Elkies28.K28Q007.datum113.exponent Elkies28.K28Q007.datum114.exponent
    Elkies28.K28Q007.datum112.root Elkies28.K28Q007.datum113.root Elkies28.K28Q007.datum114.root
    20329 20330 20331
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum112 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum112 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum112 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum113 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum113 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum113 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum114 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum114 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum114 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20331, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137049) =
      [(20329, 2), (20330, 2), (20331, 2)])

/-- Fully split scalar CSR row 137050, above 228799. -/
theorem row_137050 : ordinaryPi (FullData.A.row (137050 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 228799) := ⟨Elkies28.K28Q007.datum121.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137050 : Fin 149155) 228799
    Elkies28.K28Q007.datum121.translatedRoot Elkies28.K28Q007.datum122.translatedRoot Elkies28.K28Q007.datum123.translatedRoot
    Elkies28.K28Q007.datum121.exponent Elkies28.K28Q007.datum122.exponent Elkies28.K28Q007.datum123.exponent
    Elkies28.K28Q007.datum121.root Elkies28.K28Q007.datum122.root Elkies28.K28Q007.datum123.root
    20338 20339 20340
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum121 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum121 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum121 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum122 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum122 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum122 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum123 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum123 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum123 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20340, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137050) =
      [(20338, 2), (20339, 2), (20340, 2)])

/-- Fully split scalar CSR row 137051, above 228989. -/
theorem row_137051 : ordinaryPi (FullData.A.row (137051 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 228989) := ⟨Elkies28.K28Q007.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137051 : Fin 149155) 228989
    Elkies28.K28Q007.datum132.translatedRoot Elkies28.K28Q007.datum133.translatedRoot Elkies28.K28Q007.datum134.translatedRoot
    Elkies28.K28Q007.datum132.exponent Elkies28.K28Q007.datum133.exponent Elkies28.K28Q007.datum134.exponent
    Elkies28.K28Q007.datum132.root Elkies28.K28Q007.datum133.root Elkies28.K28Q007.datum134.root
    20349 20350 20351
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum132 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum132 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum132 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20349, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum133 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum133 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum133 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum134 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum134 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum134 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20351, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137051) =
      [(20349, 2), (20350, 2), (20351, 2)])

/-- Fully split scalar CSR row 137052, above 229003. -/
theorem row_137052 : ordinaryPi (FullData.A.row (137052 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 229003) := ⟨Elkies28.K28Q007.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137052 : Fin 149155) 229003
    Elkies28.K28Q007.datum135.translatedRoot Elkies28.K28Q007.datum136.translatedRoot Elkies28.K28Q007.datum137.translatedRoot
    Elkies28.K28Q007.datum135.exponent Elkies28.K28Q007.datum136.exponent Elkies28.K28Q007.datum137.exponent
    Elkies28.K28Q007.datum135.root Elkies28.K28Q007.datum136.root Elkies28.K28Q007.datum137.root
    20352 20353 20354
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum135 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum135 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum135 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum136 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum136 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum136 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum137 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum137 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum137 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20354, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137052) =
      [(20352, 2), (20353, 2), (20354, 2)])

/-- Fully split scalar CSR row 137053, above 229027. -/
theorem row_137053 : ordinaryPi (FullData.A.row (137053 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 229027) := ⟨Elkies28.K28Q007.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137053 : Fin 149155) 229027
    Elkies28.K28Q007.datum138.translatedRoot Elkies28.K28Q007.datum139.translatedRoot Elkies28.K28Q007.datum140.translatedRoot
    Elkies28.K28Q007.datum138.exponent Elkies28.K28Q007.datum139.exponent Elkies28.K28Q007.datum140.exponent
    Elkies28.K28Q007.datum138.root Elkies28.K28Q007.datum139.root Elkies28.K28Q007.datum140.root
    20355 20356 20357
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum138 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum138 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum138 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum139 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum139 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum139 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum140 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum140 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum140 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20357, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137053) =
      [(20355, 2), (20356, 2), (20357, 2)])

/-- Fully split scalar CSR row 137054, above 229081. -/
theorem row_137054 : ordinaryPi (FullData.A.row (137054 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 229081) := ⟨Elkies28.K28Q007.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137054 : Fin 149155) 229081
    Elkies28.K28Q007.datum142.translatedRoot Elkies28.K28Q007.datum143.translatedRoot Elkies28.K28Q007.datum144.translatedRoot
    Elkies28.K28Q007.datum142.exponent Elkies28.K28Q007.datum143.exponent Elkies28.K28Q007.datum144.exponent
    Elkies28.K28Q007.datum142.root Elkies28.K28Q007.datum143.root Elkies28.K28Q007.datum144.root
    20359 20360 20361
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum142 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum142 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum142 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum143 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum143 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum143 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum144 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum144 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum144 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20361, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137054) =
      [(20359, 2), (20360, 2), (20361, 2)])

/-- Fully split scalar CSR row 137055, above 229399. -/
theorem row_137055 : ordinaryPi (FullData.A.row (137055 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 229399) := ⟨Elkies28.K28Q007.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137055 : Fin 149155) 229399
    Elkies28.K28Q007.datum160.translatedRoot Elkies28.K28Q007.datum161.translatedRoot Elkies28.K28Q007.datum162.translatedRoot
    Elkies28.K28Q007.datum160.exponent Elkies28.K28Q007.datum161.exponent Elkies28.K28Q007.datum162.exponent
    Elkies28.K28Q007.datum160.root Elkies28.K28Q007.datum161.root Elkies28.K28Q007.datum162.root
    20377 20378 20379
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum160 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum160 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum160 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum161 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum161 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum161 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum162 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum162 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum162 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20379, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137055) =
      [(20377, 2), (20378, 2), (20379, 2)])

/-- Fully split scalar CSR row 137056, above 229403. -/
theorem row_137056 : ordinaryPi (FullData.A.row (137056 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 229403) := ⟨Elkies28.K28Q007.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137056 : Fin 149155) 229403
    Elkies28.K28Q007.datum163.translatedRoot Elkies28.K28Q007.datum164.translatedRoot Elkies28.K28Q007.datum165.translatedRoot
    Elkies28.K28Q007.datum163.exponent Elkies28.K28Q007.datum164.exponent Elkies28.K28Q007.datum165.exponent
    Elkies28.K28Q007.datum163.root Elkies28.K28Q007.datum164.root Elkies28.K28Q007.datum165.root
    20380 20381 20382
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum163 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum163 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum163 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum164 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum164 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum164 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum165 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum165 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum165 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20382, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137056) =
      [(20380, 2), (20381, 2), (20382, 2)])

/-- Fully split scalar CSR row 137057, above 229433. -/
theorem row_137057 : ordinaryPi (FullData.A.row (137057 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 229433) := ⟨Elkies28.K28Q007.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137057 : Fin 149155) 229433
    Elkies28.K28Q007.datum168.translatedRoot Elkies28.K28Q007.datum169.translatedRoot Elkies28.K28Q007.datum170.translatedRoot
    Elkies28.K28Q007.datum168.exponent Elkies28.K28Q007.datum169.exponent Elkies28.K28Q007.datum170.exponent
    Elkies28.K28Q007.datum168.root Elkies28.K28Q007.datum169.root Elkies28.K28Q007.datum170.root
    20385 20386 20387
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum168 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum168 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum168 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum169 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum169 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum169 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum170 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum170 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum170 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20387, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137057) =
      [(20385, 2), (20386, 2), (20387, 2)])

/-- Fully split scalar CSR row 137058, above 229613. -/
theorem row_137058 : ordinaryPi (FullData.A.row (137058 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 229613) := ⟨Elkies28.K28Q007.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137058 : Fin 149155) 229613
    Elkies28.K28Q007.datum180.translatedRoot Elkies28.K28Q007.datum181.translatedRoot Elkies28.K28Q007.datum182.translatedRoot
    Elkies28.K28Q007.datum180.exponent Elkies28.K28Q007.datum181.exponent Elkies28.K28Q007.datum182.exponent
    Elkies28.K28Q007.datum180.root Elkies28.K28Q007.datum181.root Elkies28.K28Q007.datum182.root
    20397 20398 20399
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum180 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum180 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum180 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum181 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum181 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum181 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum182 ∈ Elkies28.K28C101.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum182 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum182 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20399, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137058) =
      [(20397, 2), (20398, 2), (20399, 2)])

/-- Fully split scalar CSR row 137059, above 229639. -/
theorem row_137059 : ordinaryPi (FullData.A.row (137059 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 229639) := ⟨Elkies28.K28Q007.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137059 : Fin 149155) 229639
    Elkies28.K28Q007.datum185.translatedRoot Elkies28.K28Q007.datum186.translatedRoot Elkies28.K28Q007.datum187.translatedRoot
    Elkies28.K28Q007.datum185.exponent Elkies28.K28Q007.datum186.exponent Elkies28.K28Q007.datum187.exponent
    Elkies28.K28Q007.datum185.root Elkies28.K28Q007.datum186.root Elkies28.K28Q007.datum187.root
    20402 20403 20404
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum185 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum185 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum185 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum186 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum186 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum186 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum187 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum187 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum187 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20404, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137059) =
      [(20402, 2), (20403, 2), (20404, 2)])

/-- Fully split scalar CSR row 137060, above 229703. -/
theorem row_137060 : ordinaryPi (FullData.A.row (137060 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 229703) := ⟨Elkies28.K28Q007.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137060 : Fin 149155) 229703
    Elkies28.K28Q007.datum188.translatedRoot Elkies28.K28Q007.datum189.translatedRoot Elkies28.K28Q007.datum190.translatedRoot
    Elkies28.K28Q007.datum188.exponent Elkies28.K28Q007.datum189.exponent Elkies28.K28Q007.datum190.exponent
    Elkies28.K28Q007.datum188.root Elkies28.K28Q007.datum189.root Elkies28.K28Q007.datum190.root
    20405 20406 20407
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum188 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum188 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum188 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum189 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum189 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum189 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum190 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum190 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum190 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20407, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137060) =
      [(20405, 2), (20406, 2), (20407, 2)])

/-- Fully split scalar CSR row 137061, above 229771. -/
theorem row_137061 : ordinaryPi (FullData.A.row (137061 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 229771) := ⟨Elkies28.K28Q007.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137061 : Fin 149155) 229771
    Elkies28.K28Q007.datum198.translatedRoot Elkies28.K28Q007.datum199.translatedRoot Elkies28.K28Q007.datum200.translatedRoot
    Elkies28.K28Q007.datum198.exponent Elkies28.K28Q007.datum199.exponent Elkies28.K28Q007.datum200.exponent
    Elkies28.K28Q007.datum198.root Elkies28.K28Q007.datum199.root Elkies28.K28Q007.datum200.root
    20415 20416 20417
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum198 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum198 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum198 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum199 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum199 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum199 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum200 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum200 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum200 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20417, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137061) =
      [(20415, 2), (20416, 2), (20417, 2)])

/-- Fully split scalar CSR row 137062, above 229781. -/
theorem row_137062 : ordinaryPi (FullData.A.row (137062 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 229781) := ⟨Elkies28.K28Q007.datum202.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137062 : Fin 149155) 229781
    Elkies28.K28Q007.datum202.translatedRoot Elkies28.K28Q007.datum203.translatedRoot Elkies28.K28Q007.datum204.translatedRoot
    Elkies28.K28Q007.datum202.exponent Elkies28.K28Q007.datum203.exponent Elkies28.K28Q007.datum204.exponent
    Elkies28.K28Q007.datum202.root Elkies28.K28Q007.datum203.root Elkies28.K28Q007.datum204.root
    20419 20420 20421
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum202 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum202 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum202 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum203 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum203 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum203 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum204 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum204 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum204 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20421, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137062) =
      [(20419, 2), (20420, 2), (20421, 2)])

/-- Fully split scalar CSR row 137063, above 229813. -/
theorem row_137063 : ordinaryPi (FullData.A.row (137063 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 229813) := ⟨Elkies28.K28Q007.datum205.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137063 : Fin 149155) 229813
    Elkies28.K28Q007.datum205.translatedRoot Elkies28.K28Q007.datum206.translatedRoot Elkies28.K28Q007.datum207.translatedRoot
    Elkies28.K28Q007.datum205.exponent Elkies28.K28Q007.datum206.exponent Elkies28.K28Q007.datum207.exponent
    Elkies28.K28Q007.datum205.root Elkies28.K28Q007.datum206.root Elkies28.K28Q007.datum207.root
    20422 20423 20424
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum205 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum205 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum205 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20422, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum206 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum206 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum206 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum207 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum207 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum207 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20424, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137063) =
      [(20422, 2), (20423, 2), (20424, 2)])

/-- Fully split scalar CSR row 137064, above 229937. -/
theorem row_137064 : ordinaryPi (FullData.A.row (137064 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 229937) := ⟨Elkies28.K28Q007.datum214.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137064 : Fin 149155) 229937
    Elkies28.K28Q007.datum214.translatedRoot Elkies28.K28Q007.datum215.translatedRoot Elkies28.K28Q007.datum216.translatedRoot
    Elkies28.K28Q007.datum214.exponent Elkies28.K28Q007.datum215.exponent Elkies28.K28Q007.datum216.exponent
    Elkies28.K28Q007.datum214.root Elkies28.K28Q007.datum215.root Elkies28.K28Q007.datum216.root
    20431 20432 20433
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum214 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum214 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum214 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum215 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum215 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum215 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum216 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum216 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum216 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20433, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137064) =
      [(20431, 2), (20432, 2), (20433, 2)])

/-- Fully split scalar CSR row 137065, above 229939. -/
theorem row_137065 : ordinaryPi (FullData.A.row (137065 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 229939) := ⟨Elkies28.K28Q007.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137065 : Fin 149155) 229939
    Elkies28.K28Q007.datum217.translatedRoot Elkies28.K28Q007.datum218.translatedRoot Elkies28.K28Q007.datum219.translatedRoot
    Elkies28.K28Q007.datum217.exponent Elkies28.K28Q007.datum218.exponent Elkies28.K28Q007.datum219.exponent
    Elkies28.K28Q007.datum217.root Elkies28.K28Q007.datum218.root Elkies28.K28Q007.datum219.root
    20434 20435 20436
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum217 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum217 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum217 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20434, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum218 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum218 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum218 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum219 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum219 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum219 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20436, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137065) =
      [(20434, 2), (20435, 2), (20436, 2)])

/-- Fully split scalar CSR row 137066, above 230003. -/
theorem row_137066 : ordinaryPi (FullData.A.row (137066 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 230003) := ⟨Elkies28.K28Q007.datum223.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137066 : Fin 149155) 230003
    Elkies28.K28Q007.datum223.translatedRoot Elkies28.K28Q007.datum224.translatedRoot Elkies28.K28Q007.datum225.translatedRoot
    Elkies28.K28Q007.datum223.exponent Elkies28.K28Q007.datum224.exponent Elkies28.K28Q007.datum225.exponent
    Elkies28.K28Q007.datum223.root Elkies28.K28Q007.datum224.root Elkies28.K28Q007.datum225.root
    20440 20441 20442
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum223 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum223 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum223 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum224 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum224 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum224 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum225 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum225 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum225 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20442, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137066) =
      [(20440, 2), (20441, 2), (20442, 2)])

/-- Fully split scalar CSR row 137067, above 230059. -/
theorem row_137067 : ordinaryPi (FullData.A.row (137067 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 230059) := ⟨Elkies28.K28Q007.datum228.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137067 : Fin 149155) 230059
    Elkies28.K28Q007.datum228.translatedRoot Elkies28.K28Q007.datum229.translatedRoot Elkies28.K28Q007.datum230.translatedRoot
    Elkies28.K28Q007.datum228.exponent Elkies28.K28Q007.datum229.exponent Elkies28.K28Q007.datum230.exponent
    Elkies28.K28Q007.datum228.root Elkies28.K28Q007.datum229.root Elkies28.K28Q007.datum230.root
    20445 20446 20447
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum228 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum228 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum228 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum229 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum229 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum229 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum230 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum230 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum230 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20447, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137067) =
      [(20445, 2), (20446, 2), (20447, 2)])

/-- Fully split scalar CSR row 137068, above 230077. -/
theorem row_137068 : ordinaryPi (FullData.A.row (137068 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 230077) := ⟨Elkies28.K28Q007.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137068 : Fin 149155) 230077
    Elkies28.K28Q007.datum232.translatedRoot Elkies28.K28Q007.datum233.translatedRoot Elkies28.K28Q007.datum234.translatedRoot
    Elkies28.K28Q007.datum232.exponent Elkies28.K28Q007.datum233.exponent Elkies28.K28Q007.datum234.exponent
    Elkies28.K28Q007.datum232.root Elkies28.K28Q007.datum233.root Elkies28.K28Q007.datum234.root
    20449 20450 20451
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum232 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum232 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum232 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum233 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum233 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum233 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum234 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum234 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum234 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20451, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137068) =
      [(20449, 2), (20450, 2), (20451, 2)])

/-- Fully split scalar CSR row 137069, above 230081. -/
theorem row_137069 : ordinaryPi (FullData.A.row (137069 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 230081) := ⟨Elkies28.K28Q007.datum235.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137069 : Fin 149155) 230081
    Elkies28.K28Q007.datum235.translatedRoot Elkies28.K28Q007.datum236.translatedRoot Elkies28.K28Q007.datum237.translatedRoot
    Elkies28.K28Q007.datum235.exponent Elkies28.K28Q007.datum236.exponent Elkies28.K28Q007.datum237.exponent
    Elkies28.K28Q007.datum235.root Elkies28.K28Q007.datum236.root Elkies28.K28Q007.datum237.root
    20452 20453 20454
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum235 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum235 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum235 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum236 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum236 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum236 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum237 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum237 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum237 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20454, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137069) =
      [(20452, 2), (20453, 2), (20454, 2)])

/-- Fully split scalar CSR row 137070, above 230309. -/
theorem row_137070 : ordinaryPi (FullData.A.row (137070 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 230309) := ⟨Elkies28.K28Q007.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137070 : Fin 149155) 230309
    Elkies28.K28Q007.datum254.translatedRoot Elkies28.K28Q007.datum255.translatedRoot Elkies28.K28Q007.datum256.translatedRoot
    Elkies28.K28Q007.datum254.exponent Elkies28.K28Q007.datum255.exponent Elkies28.K28Q007.datum256.exponent
    Elkies28.K28Q007.datum254.root Elkies28.K28Q007.datum255.root Elkies28.K28Q007.datum256.root
    20471 20472 20473
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum254 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum254 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum254 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum255 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum255 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum255 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum256 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum256 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum256 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20473, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137070) =
      [(20471, 2), (20472, 2), (20473, 2)])

/-- Fully split scalar CSR row 137071, above 230471. -/
theorem row_137071 : ordinaryPi (FullData.A.row (137071 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 230471) := ⟨Elkies28.K28Q007.datum263.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137071 : Fin 149155) 230471
    Elkies28.K28Q007.datum263.translatedRoot Elkies28.K28Q007.datum264.translatedRoot Elkies28.K28Q007.datum265.translatedRoot
    Elkies28.K28Q007.datum263.exponent Elkies28.K28Q007.datum264.exponent Elkies28.K28Q007.datum265.exponent
    Elkies28.K28Q007.datum263.root Elkies28.K28Q007.datum264.root Elkies28.K28Q007.datum265.root
    20480 20481 20482
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum263 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum263 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum263 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20480, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum264 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum264 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum264 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum265 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum265 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum265 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20482, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137071) =
      [(20480, 2), (20481, 2), (20482, 2)])

/-- Fully split scalar CSR row 137072, above 230663. -/
theorem row_137072 : ordinaryPi (FullData.A.row (137072 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 230663) := ⟨Elkies28.K28Q007.datum273.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137072 : Fin 149155) 230663
    Elkies28.K28Q007.datum273.translatedRoot Elkies28.K28Q007.datum274.translatedRoot Elkies28.K28Q007.datum275.translatedRoot
    Elkies28.K28Q007.datum273.exponent Elkies28.K28Q007.datum274.exponent Elkies28.K28Q007.datum275.exponent
    Elkies28.K28Q007.datum273.root Elkies28.K28Q007.datum274.root Elkies28.K28Q007.datum275.root
    20490 20491 20492
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum273 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum273 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum273 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20490, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum274 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum274 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum274 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20491, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum275 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum275 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum275 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20492, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137072) =
      [(20490, 2), (20491, 2), (20492, 2)])

/-- Fully split scalar CSR row 137073, above 230719. -/
theorem row_137073 : ordinaryPi (FullData.A.row (137073 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 230719) := ⟨Elkies28.K28Q007.datum278.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137073 : Fin 149155) 230719
    Elkies28.K28Q007.datum278.translatedRoot Elkies28.K28Q007.datum279.translatedRoot Elkies28.K28Q007.datum280.translatedRoot
    Elkies28.K28Q007.datum278.exponent Elkies28.K28Q007.datum279.exponent Elkies28.K28Q007.datum280.exponent
    Elkies28.K28Q007.datum278.root Elkies28.K28Q007.datum279.root Elkies28.K28Q007.datum280.root
    20495 20496 20497
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum278 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum278 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum278 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum279 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum279 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum279 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum280 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum280 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum280 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20497, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137073) =
      [(20495, 2), (20496, 2), (20497, 2)])

/-- Fully split scalar CSR row 137074, above 230773. -/
theorem row_137074 : ordinaryPi (FullData.A.row (137074 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 230773) := ⟨Elkies28.K28Q007.datum283.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137074 : Fin 149155) 230773
    Elkies28.K28Q007.datum283.translatedRoot Elkies28.K28Q007.datum284.translatedRoot Elkies28.K28Q007.datum285.translatedRoot
    Elkies28.K28Q007.datum283.exponent Elkies28.K28Q007.datum284.exponent Elkies28.K28Q007.datum285.exponent
    Elkies28.K28Q007.datum283.root Elkies28.K28Q007.datum284.root Elkies28.K28Q007.datum285.root
    20500 20501 20502
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum283 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum283 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum283 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum284 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum284 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum284 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum285 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum285 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum285 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20502, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137074) =
      [(20500, 2), (20501, 2), (20502, 2)])

/-- Fully split scalar CSR row 137075, above 230959. -/
theorem row_137075 : ordinaryPi (FullData.A.row (137075 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 230959) := ⟨Elkies28.K28Q007.datum294.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137075 : Fin 149155) 230959
    Elkies28.K28Q007.datum294.translatedRoot Elkies28.K28Q007.datum295.translatedRoot Elkies28.K28Q007.datum296.translatedRoot
    Elkies28.K28Q007.datum294.exponent Elkies28.K28Q007.datum295.exponent Elkies28.K28Q007.datum296.exponent
    Elkies28.K28Q007.datum294.root Elkies28.K28Q007.datum295.root Elkies28.K28Q007.datum296.root
    20511 20512 20513
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum294 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum294 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum294 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum295 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum295 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum295 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum296 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum296 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum296 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20513, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137075) =
      [(20511, 2), (20512, 2), (20513, 2)])

/-- Fully split scalar CSR row 137076, above 230999. -/
theorem row_137076 : ordinaryPi (FullData.A.row (137076 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 230999) := ⟨Elkies28.K28Q007.datum297.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137076 : Fin 149155) 230999
    Elkies28.K28Q007.datum297.translatedRoot Elkies28.K28Q007.datum298.translatedRoot Elkies28.K28Q007.datum299.translatedRoot
    Elkies28.K28Q007.datum297.exponent Elkies28.K28Q007.datum298.exponent Elkies28.K28Q007.datum299.exponent
    Elkies28.K28Q007.datum297.root Elkies28.K28Q007.datum298.root Elkies28.K28Q007.datum299.root
    20514 20515 20516
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum297 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum297 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum297 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum298 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum298 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum298 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum299 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum299 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum299 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20516, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137076) =
      [(20514, 2), (20515, 2), (20516, 2)])

/-- Fully split scalar CSR row 137077, above 231019. -/
theorem row_137077 : ordinaryPi (FullData.A.row (137077 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 231019) := ⟨Elkies28.K28Q007.datum300.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137077 : Fin 149155) 231019
    Elkies28.K28Q007.datum300.translatedRoot Elkies28.K28Q007.datum301.translatedRoot Elkies28.K28Q007.datum302.translatedRoot
    Elkies28.K28Q007.datum300.exponent Elkies28.K28Q007.datum301.exponent Elkies28.K28Q007.datum302.exponent
    Elkies28.K28Q007.datum300.root Elkies28.K28Q007.datum301.root Elkies28.K28Q007.datum302.root
    20517 20518 20519
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum300 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum300 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum300 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum301 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum301 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum301 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum302 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum302 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum302 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20519, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137077) =
      [(20517, 2), (20518, 2), (20519, 2)])

/-- Fully split scalar CSR row 137078, above 231053. -/
theorem row_137078 : ordinaryPi (FullData.A.row (137078 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 231053) := ⟨Elkies28.K28Q007.datum305.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137078 : Fin 149155) 231053
    Elkies28.K28Q007.datum305.translatedRoot Elkies28.K28Q007.datum306.translatedRoot Elkies28.K28Q007.datum307.translatedRoot
    Elkies28.K28Q007.datum305.exponent Elkies28.K28Q007.datum306.exponent Elkies28.K28Q007.datum307.exponent
    Elkies28.K28Q007.datum305.root Elkies28.K28Q007.datum306.root Elkies28.K28Q007.datum307.root
    20522 20523 20524
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum305 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum305 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum305 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum306 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum306 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum306 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum307 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum307 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum307 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20524, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137078) =
      [(20522, 2), (20523, 2), (20524, 2)])

/-- Fully split scalar CSR row 137079, above 231299. -/
theorem row_137079 : ordinaryPi (FullData.A.row (137079 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 231299) := ⟨Elkies28.K28Q007.datum315.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137079 : Fin 149155) 231299
    Elkies28.K28Q007.datum315.translatedRoot Elkies28.K28Q007.datum316.translatedRoot Elkies28.K28Q007.datum317.translatedRoot
    Elkies28.K28Q007.datum315.exponent Elkies28.K28Q007.datum316.exponent Elkies28.K28Q007.datum317.exponent
    Elkies28.K28Q007.datum315.root Elkies28.K28Q007.datum316.root Elkies28.K28Q007.datum317.root
    20532 20533 20534
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum315 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum315 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum315 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum316 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum316 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum316 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum317 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum317 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum317 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20534, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137079) =
      [(20532, 2), (20533, 2), (20534, 2)])

/-- Fully split scalar CSR row 137080, above 231367. -/
theorem row_137080 : ordinaryPi (FullData.A.row (137080 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 231367) := ⟨Elkies28.K28Q007.datum322.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137080 : Fin 149155) 231367
    Elkies28.K28Q007.datum322.translatedRoot Elkies28.K28Q007.datum323.translatedRoot Elkies28.K28Q007.datum324.translatedRoot
    Elkies28.K28Q007.datum322.exponent Elkies28.K28Q007.datum323.exponent Elkies28.K28Q007.datum324.exponent
    Elkies28.K28Q007.datum322.root Elkies28.K28Q007.datum323.root Elkies28.K28Q007.datum324.root
    20539 20540 20541
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum322 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum322 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum322 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum323 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum323 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum323 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum324 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum324 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum324 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20541, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137080) =
      [(20539, 2), (20540, 2), (20541, 2)])

/-- Fully split scalar CSR row 137081, above 231461. -/
theorem row_137081 : ordinaryPi (FullData.A.row (137081 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 231461) := ⟨Elkies28.K28Q007.datum330.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137081 : Fin 149155) 231461
    Elkies28.K28Q007.datum330.translatedRoot Elkies28.K28Q007.datum331.translatedRoot Elkies28.K28Q007.datum332.translatedRoot
    Elkies28.K28Q007.datum330.exponent Elkies28.K28Q007.datum331.exponent Elkies28.K28Q007.datum332.exponent
    Elkies28.K28Q007.datum330.root Elkies28.K28Q007.datum331.root Elkies28.K28Q007.datum332.root
    20547 20548 20549
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum330 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum330 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum330 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum331 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum331 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum331 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum332 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum332 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum332 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20549, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137081) =
      [(20547, 2), (20548, 2), (20549, 2)])

/-- Fully split scalar CSR row 137082, above 231479. -/
theorem row_137082 : ordinaryPi (FullData.A.row (137082 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 231479) := ⟨Elkies28.K28Q007.datum334.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137082 : Fin 149155) 231479
    Elkies28.K28Q007.datum334.translatedRoot Elkies28.K28Q007.datum335.translatedRoot Elkies28.K28Q007.datum336.translatedRoot
    Elkies28.K28Q007.datum334.exponent Elkies28.K28Q007.datum335.exponent Elkies28.K28Q007.datum336.exponent
    Elkies28.K28Q007.datum334.root Elkies28.K28Q007.datum335.root Elkies28.K28Q007.datum336.root
    20551 20552 20553
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum334 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum334 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum334 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum335 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum335 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum335 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum336 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum336 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum336 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20553, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137082) =
      [(20551, 2), (20552, 2), (20553, 2)])

/-- Fully split scalar CSR row 137083, above 231529. -/
theorem row_137083 : ordinaryPi (FullData.A.row (137083 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 231529) := ⟨Elkies28.K28Q007.datum339.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137083 : Fin 149155) 231529
    Elkies28.K28Q007.datum339.translatedRoot Elkies28.K28Q007.datum340.translatedRoot Elkies28.K28Q007.datum341.translatedRoot
    Elkies28.K28Q007.datum339.exponent Elkies28.K28Q007.datum340.exponent Elkies28.K28Q007.datum341.exponent
    Elkies28.K28Q007.datum339.root Elkies28.K28Q007.datum340.root Elkies28.K28Q007.datum341.root
    20556 20557 20558
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum339 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum339 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum339 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum340 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum340 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum340 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum341 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum341 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum341 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20558, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137083) =
      [(20556, 2), (20557, 2), (20558, 2)])

/-- Fully split scalar CSR row 137084, above 231547. -/
theorem row_137084 : ordinaryPi (FullData.A.row (137084 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 231547) := ⟨Elkies28.K28Q007.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137084 : Fin 149155) 231547
    Elkies28.K28Q007.datum343.translatedRoot Elkies28.K28Q007.datum344.translatedRoot Elkies28.K28Q007.datum345.translatedRoot
    Elkies28.K28Q007.datum343.exponent Elkies28.K28Q007.datum344.exponent Elkies28.K28Q007.datum345.exponent
    Elkies28.K28Q007.datum343.root Elkies28.K28Q007.datum344.root Elkies28.K28Q007.datum345.root
    20560 20561 20562
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum343 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum343 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum343 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum344 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum344 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum344 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum345 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum345 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum345 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20562, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137084) =
      [(20560, 2), (20561, 2), (20562, 2)])

/-- Fully split scalar CSR row 137085, above 231779. -/
theorem row_137085 : ordinaryPi (FullData.A.row (137085 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 231779) := ⟨Elkies28.K28Q007.datum355.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137085 : Fin 149155) 231779
    Elkies28.K28Q007.datum355.translatedRoot Elkies28.K28Q007.datum356.translatedRoot Elkies28.K28Q007.datum357.translatedRoot
    Elkies28.K28Q007.datum355.exponent Elkies28.K28Q007.datum356.exponent Elkies28.K28Q007.datum357.exponent
    Elkies28.K28Q007.datum355.root Elkies28.K28Q007.datum356.root Elkies28.K28Q007.datum357.root
    20572 20573 20574
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum355 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum355 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum355 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum356 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum356 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum356 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20573, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum357 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum357 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum357 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20574, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137085) =
      [(20572, 2), (20573, 2), (20574, 2)])

/-- Fully split scalar CSR row 137086, above 231823. -/
theorem row_137086 : ordinaryPi (FullData.A.row (137086 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 231823) := ⟨Elkies28.K28Q007.datum361.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137086 : Fin 149155) 231823
    Elkies28.K28Q007.datum361.translatedRoot Elkies28.K28Q007.datum362.translatedRoot Elkies28.K28Q007.datum363.translatedRoot
    Elkies28.K28Q007.datum361.exponent Elkies28.K28Q007.datum362.exponent Elkies28.K28Q007.datum363.exponent
    Elkies28.K28Q007.datum361.root Elkies28.K28Q007.datum362.root Elkies28.K28Q007.datum363.root
    20578 20579 20580
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum361 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum361 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum361 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum362 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum362 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum362 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum363 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum363 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum363 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20580, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137086) =
      [(20578, 2), (20579, 2), (20580, 2)])

/-- Fully split scalar CSR row 137087, above 232117. -/
theorem row_137087 : ordinaryPi (FullData.A.row (137087 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 232117) := ⟨Elkies28.K28Q007.datum378.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137087 : Fin 149155) 232117
    Elkies28.K28Q007.datum378.translatedRoot Elkies28.K28Q007.datum379.translatedRoot Elkies28.K28Q007.datum380.translatedRoot
    Elkies28.K28Q007.datum378.exponent Elkies28.K28Q007.datum379.exponent Elkies28.K28Q007.datum380.exponent
    Elkies28.K28Q007.datum378.root Elkies28.K28Q007.datum379.root Elkies28.K28Q007.datum380.root
    20595 20596 20597
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum378 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum378 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum378 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum379 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum379 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum379 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum380 ∈ Elkies28.K28C102.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum380 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum380 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20597, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137087) =
      [(20595, 2), (20596, 2), (20597, 2)])

/-- Fully split scalar CSR row 137088, above 232187. -/
theorem row_137088 : ordinaryPi (FullData.A.row (137088 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 232187) := ⟨Elkies28.K28Q007.datum384.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137088 : Fin 149155) 232187
    Elkies28.K28Q007.datum384.translatedRoot Elkies28.K28Q007.datum385.translatedRoot Elkies28.K28Q007.datum386.translatedRoot
    Elkies28.K28Q007.datum384.exponent Elkies28.K28Q007.datum385.exponent Elkies28.K28Q007.datum386.exponent
    Elkies28.K28Q007.datum384.root Elkies28.K28Q007.datum385.root Elkies28.K28Q007.datum386.root
    20601 20602 20603
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum384 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum384 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum384 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum385 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum385 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum385 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum386 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum386 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum386 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20603, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137088) =
      [(20601, 2), (20602, 2), (20603, 2)])

/-- Fully split scalar CSR row 137089, above 232259. -/
theorem row_137089 : ordinaryPi (FullData.A.row (137089 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 232259) := ⟨Elkies28.K28Q007.datum390.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137089 : Fin 149155) 232259
    Elkies28.K28Q007.datum390.translatedRoot Elkies28.K28Q007.datum391.translatedRoot Elkies28.K28Q007.datum392.translatedRoot
    Elkies28.K28Q007.datum390.exponent Elkies28.K28Q007.datum391.exponent Elkies28.K28Q007.datum392.exponent
    Elkies28.K28Q007.datum390.root Elkies28.K28Q007.datum391.root Elkies28.K28Q007.datum392.root
    20607 20608 20609
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum390 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum390 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum390 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20607, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum391 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum391 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum391 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum392 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum392 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum392 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20609, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137089) =
      [(20607, 2), (20608, 2), (20609, 2)])

/-- Fully split scalar CSR row 137090, above 232439. -/
theorem row_137090 : ordinaryPi (FullData.A.row (137090 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 232439) := ⟨Elkies28.K28Q008.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137090 : Fin 149155) 232439
    Elkies28.K28Q008.datum002.translatedRoot Elkies28.K28Q008.datum003.translatedRoot Elkies28.K28Q008.datum004.translatedRoot
    Elkies28.K28Q008.datum002.exponent Elkies28.K28Q008.datum003.exponent Elkies28.K28Q008.datum004.exponent
    Elkies28.K28Q008.datum002.root Elkies28.K28Q008.datum003.root Elkies28.K28Q008.datum004.root
    20619 20620 20621
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum002 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum002 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum002 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum003 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum003 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum003 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum004 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum004 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum004 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20621, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137090) =
      [(20619, 2), (20620, 2), (20621, 2)])

/-- Fully split scalar CSR row 137091, above 232457. -/
theorem row_137091 : ordinaryPi (FullData.A.row (137091 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 232457) := ⟨Elkies28.K28Q008.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137091 : Fin 149155) 232457
    Elkies28.K28Q008.datum005.translatedRoot Elkies28.K28Q008.datum006.translatedRoot Elkies28.K28Q008.datum007.translatedRoot
    Elkies28.K28Q008.datum005.exponent Elkies28.K28Q008.datum006.exponent Elkies28.K28Q008.datum007.exponent
    Elkies28.K28Q008.datum005.root Elkies28.K28Q008.datum006.root Elkies28.K28Q008.datum007.root
    20622 20623 20624
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum005 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum005 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum005 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum006 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum006 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum006 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum007 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum007 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum007 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20624, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137091) =
      [(20622, 2), (20623, 2), (20624, 2)])

/-- Fully split scalar CSR row 137092, above 232487. -/
theorem row_137092 : ordinaryPi (FullData.A.row (137092 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 232487) := ⟨Elkies28.K28Q008.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137092 : Fin 149155) 232487
    Elkies28.K28Q008.datum009.translatedRoot Elkies28.K28Q008.datum010.translatedRoot Elkies28.K28Q008.datum011.translatedRoot
    Elkies28.K28Q008.datum009.exponent Elkies28.K28Q008.datum010.exponent Elkies28.K28Q008.datum011.exponent
    Elkies28.K28Q008.datum009.root Elkies28.K28Q008.datum010.root Elkies28.K28Q008.datum011.root
    20626 20627 20628
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum009 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum009 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum009 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20626, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum010 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum010 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum010 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum011 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum011 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum011 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20628, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137092) =
      [(20626, 2), (20627, 2), (20628, 2)])

/-- Fully split scalar CSR row 137093, above 232513. -/
theorem row_137093 : ordinaryPi (FullData.A.row (137093 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 232513) := ⟨Elkies28.K28Q008.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137093 : Fin 149155) 232513
    Elkies28.K28Q008.datum013.translatedRoot Elkies28.K28Q008.datum014.translatedRoot Elkies28.K28Q008.datum015.translatedRoot
    Elkies28.K28Q008.datum013.exponent Elkies28.K28Q008.datum014.exponent Elkies28.K28Q008.datum015.exponent
    Elkies28.K28Q008.datum013.root Elkies28.K28Q008.datum014.root Elkies28.K28Q008.datum015.root
    20630 20631 20632
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum013 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum013 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum013 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum014 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum014 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum014 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum015 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum015 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum015 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20632, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137093) =
      [(20630, 2), (20631, 2), (20632, 2)])

/-- Fully split scalar CSR row 137094, above 232523. -/
theorem row_137094 : ordinaryPi (FullData.A.row (137094 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 232523) := ⟨Elkies28.K28Q008.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137094 : Fin 149155) 232523
    Elkies28.K28Q008.datum016.translatedRoot Elkies28.K28Q008.datum017.translatedRoot Elkies28.K28Q008.datum018.translatedRoot
    Elkies28.K28Q008.datum016.exponent Elkies28.K28Q008.datum017.exponent Elkies28.K28Q008.datum018.exponent
    Elkies28.K28Q008.datum016.root Elkies28.K28Q008.datum017.root Elkies28.K28Q008.datum018.root
    20633 20634 20635
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum016 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum016 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum016 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum017 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum017 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum017 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum018 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum018 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum018 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20635, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137094) =
      [(20633, 2), (20634, 2), (20635, 2)])

/-- Fully split scalar CSR row 137095, above 232709. -/
theorem row_137095 : ordinaryPi (FullData.A.row (137095 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 232709) := ⟨Elkies28.K28Q008.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137095 : Fin 149155) 232709
    Elkies28.K28Q008.datum025.translatedRoot Elkies28.K28Q008.datum026.translatedRoot Elkies28.K28Q008.datum027.translatedRoot
    Elkies28.K28Q008.datum025.exponent Elkies28.K28Q008.datum026.exponent Elkies28.K28Q008.datum027.exponent
    Elkies28.K28Q008.datum025.root Elkies28.K28Q008.datum026.root Elkies28.K28Q008.datum027.root
    20642 20643 20644
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum025 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum025 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum025 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum026 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum026 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum026 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum027 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum027 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum027 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20644, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137095) =
      [(20642, 2), (20643, 2), (20644, 2)])

/-- Fully split scalar CSR row 137096, above 232801. -/
theorem row_137096 : ordinaryPi (FullData.A.row (137096 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 232801) := ⟨Elkies28.K28Q008.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137096 : Fin 149155) 232801
    Elkies28.K28Q008.datum032.translatedRoot Elkies28.K28Q008.datum033.translatedRoot Elkies28.K28Q008.datum034.translatedRoot
    Elkies28.K28Q008.datum032.exponent Elkies28.K28Q008.datum033.exponent Elkies28.K28Q008.datum034.exponent
    Elkies28.K28Q008.datum032.root Elkies28.K28Q008.datum033.root Elkies28.K28Q008.datum034.root
    20649 20650 20651
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum032 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum032 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum033 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum033 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum033 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum034 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum034 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum034 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20651, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137096) =
      [(20649, 2), (20650, 2), (20651, 2)])

/-- Fully split scalar CSR row 137097, above 232919. -/
theorem row_137097 : ordinaryPi (FullData.A.row (137097 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 232919) := ⟨Elkies28.K28Q008.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137097 : Fin 149155) 232919
    Elkies28.K28Q008.datum043.translatedRoot Elkies28.K28Q008.datum044.translatedRoot Elkies28.K28Q008.datum045.translatedRoot
    Elkies28.K28Q008.datum043.exponent Elkies28.K28Q008.datum044.exponent Elkies28.K28Q008.datum045.exponent
    Elkies28.K28Q008.datum043.root Elkies28.K28Q008.datum044.root Elkies28.K28Q008.datum045.root
    20660 20661 20662
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum043 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum043 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum043 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum044 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum044 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum044 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum045 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum045 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum045 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20662, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137097) =
      [(20660, 2), (20661, 2), (20662, 2)])

/-- Fully split scalar CSR row 137098, above 232937. -/
theorem row_137098 : ordinaryPi (FullData.A.row (137098 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 232937) := ⟨Elkies28.K28Q008.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137098 : Fin 149155) 232937
    Elkies28.K28Q008.datum046.translatedRoot Elkies28.K28Q008.datum047.translatedRoot Elkies28.K28Q008.datum048.translatedRoot
    Elkies28.K28Q008.datum046.exponent Elkies28.K28Q008.datum047.exponent Elkies28.K28Q008.datum048.exponent
    Elkies28.K28Q008.datum046.root Elkies28.K28Q008.datum047.root Elkies28.K28Q008.datum048.root
    20663 20664 20665
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum046 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum046 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum046 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum047 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum047 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum047 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum048 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum048 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum048 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20665, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137098) =
      [(20663, 2), (20664, 2), (20665, 2)])

/-- Fully split scalar CSR row 137099, above 232987. -/
theorem row_137099 : ordinaryPi (FullData.A.row (137099 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 232987) := ⟨Elkies28.K28Q008.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137099 : Fin 149155) 232987
    Elkies28.K28Q008.datum049.translatedRoot Elkies28.K28Q008.datum050.translatedRoot Elkies28.K28Q008.datum051.translatedRoot
    Elkies28.K28Q008.datum049.exponent Elkies28.K28Q008.datum050.exponent Elkies28.K28Q008.datum051.exponent
    Elkies28.K28Q008.datum049.root Elkies28.K28Q008.datum050.root Elkies28.K28Q008.datum051.root
    20666 20667 20668
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum049 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum049 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum049 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum050 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum050 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum050 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum051 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum051 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum051 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20668, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137099) =
      [(20666, 2), (20667, 2), (20668, 2)])

/-- Fully split scalar CSR row 137100, above 233069. -/
theorem row_137100 : ordinaryPi (FullData.A.row (137100 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 233069) := ⟨Elkies28.K28Q008.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137100 : Fin 149155) 233069
    Elkies28.K28Q008.datum053.translatedRoot Elkies28.K28Q008.datum054.translatedRoot Elkies28.K28Q008.datum055.translatedRoot
    Elkies28.K28Q008.datum053.exponent Elkies28.K28Q008.datum054.exponent Elkies28.K28Q008.datum055.exponent
    Elkies28.K28Q008.datum053.root Elkies28.K28Q008.datum054.root Elkies28.K28Q008.datum055.root
    20670 20671 20672
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum053 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum053 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum053 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum054 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum054 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum054 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum055 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum055 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum055 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20672, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137100) =
      [(20670, 2), (20671, 2), (20672, 2)])

/-- Fully split scalar CSR row 137101, above 233083. -/
theorem row_137101 : ordinaryPi (FullData.A.row (137101 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 233083) := ⟨Elkies28.K28Q008.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137101 : Fin 149155) 233083
    Elkies28.K28Q008.datum056.translatedRoot Elkies28.K28Q008.datum057.translatedRoot Elkies28.K28Q008.datum058.translatedRoot
    Elkies28.K28Q008.datum056.exponent Elkies28.K28Q008.datum057.exponent Elkies28.K28Q008.datum058.exponent
    Elkies28.K28Q008.datum056.root Elkies28.K28Q008.datum057.root Elkies28.K28Q008.datum058.root
    20673 20674 20675
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum056 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum056 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum056 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum057 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum057 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum057 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20674, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum058 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum058 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum058 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20675, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137101) =
      [(20673, 2), (20674, 2), (20675, 2)])

/-- Fully split scalar CSR row 137102, above 233141. -/
theorem row_137102 : ordinaryPi (FullData.A.row (137102 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 233141) := ⟨Elkies28.K28Q008.datum060.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137102 : Fin 149155) 233141
    Elkies28.K28Q008.datum060.translatedRoot Elkies28.K28Q008.datum061.translatedRoot Elkies28.K28Q008.datum062.translatedRoot
    Elkies28.K28Q008.datum060.exponent Elkies28.K28Q008.datum061.exponent Elkies28.K28Q008.datum062.exponent
    Elkies28.K28Q008.datum060.root Elkies28.K28Q008.datum061.root Elkies28.K28Q008.datum062.root
    20677 20678 20679
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum060 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum060 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum060 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum061 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum061 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum061 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum062 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum062 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum062 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20679, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137102) =
      [(20677, 2), (20678, 2), (20679, 2)])

/-- Fully split scalar CSR row 137103, above 233161. -/
theorem row_137103 : ordinaryPi (FullData.A.row (137103 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 233161) := ⟨Elkies28.K28Q008.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137103 : Fin 149155) 233161
    Elkies28.K28Q008.datum065.translatedRoot Elkies28.K28Q008.datum066.translatedRoot Elkies28.K28Q008.datum067.translatedRoot
    Elkies28.K28Q008.datum065.exponent Elkies28.K28Q008.datum066.exponent Elkies28.K28Q008.datum067.exponent
    Elkies28.K28Q008.datum065.root Elkies28.K28Q008.datum066.root Elkies28.K28Q008.datum067.root
    20682 20683 20684
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum065 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum065 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum065 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20682, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum066 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum066 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum066 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20683, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum067 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum067 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum067 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20684, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137103) =
      [(20682, 2), (20683, 2), (20684, 2)])

/-- Fully split scalar CSR row 137104, above 233293. -/
theorem row_137104 : ordinaryPi (FullData.A.row (137104 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 233293) := ⟨Elkies28.K28Q008.datum073.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137104 : Fin 149155) 233293
    Elkies28.K28Q008.datum073.translatedRoot Elkies28.K28Q008.datum074.translatedRoot Elkies28.K28Q008.datum075.translatedRoot
    Elkies28.K28Q008.datum073.exponent Elkies28.K28Q008.datum074.exponent Elkies28.K28Q008.datum075.exponent
    Elkies28.K28Q008.datum073.root Elkies28.K28Q008.datum074.root Elkies28.K28Q008.datum075.root
    20690 20691 20692
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum073 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum073 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum073 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum074 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum074 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum074 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum075 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum075 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum075 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20692, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137104) =
      [(20690, 2), (20691, 2), (20692, 2)])

/-- Fully split scalar CSR row 137105, above 233549. -/
theorem row_137105 : ordinaryPi (FullData.A.row (137105 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 233549) := ⟨Elkies28.K28Q008.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137105 : Fin 149155) 233549
    Elkies28.K28Q008.datum089.translatedRoot Elkies28.K28Q008.datum090.translatedRoot Elkies28.K28Q008.datum091.translatedRoot
    Elkies28.K28Q008.datum089.exponent Elkies28.K28Q008.datum090.exponent Elkies28.K28Q008.datum091.exponent
    Elkies28.K28Q008.datum089.root Elkies28.K28Q008.datum090.root Elkies28.K28Q008.datum091.root
    20706 20707 20708
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum089 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum089 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum089 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum090 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum090 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum090 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum091 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum091 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum091 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20708, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137105) =
      [(20706, 2), (20707, 2), (20708, 2)])

/-- Fully split scalar CSR row 137106, above 233591. -/
theorem row_137106 : ordinaryPi (FullData.A.row (137106 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 233591) := ⟨Elkies28.K28Q008.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137106 : Fin 149155) 233591
    Elkies28.K28Q008.datum094.translatedRoot Elkies28.K28Q008.datum095.translatedRoot Elkies28.K28Q008.datum096.translatedRoot
    Elkies28.K28Q008.datum094.exponent Elkies28.K28Q008.datum095.exponent Elkies28.K28Q008.datum096.exponent
    Elkies28.K28Q008.datum094.root Elkies28.K28Q008.datum095.root Elkies28.K28Q008.datum096.root
    20711 20712 20713
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum094 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum094 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum094 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum095 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum095 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum095 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum096 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum096 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum096 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20713, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137106) =
      [(20711, 2), (20712, 2), (20713, 2)])

/-- Fully split scalar CSR row 137107, above 233609. -/
theorem row_137107 : ordinaryPi (FullData.A.row (137107 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 233609) := ⟨Elkies28.K28Q008.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137107 : Fin 149155) 233609
    Elkies28.K28Q008.datum098.translatedRoot Elkies28.K28Q008.datum099.translatedRoot Elkies28.K28Q008.datum100.translatedRoot
    Elkies28.K28Q008.datum098.exponent Elkies28.K28Q008.datum099.exponent Elkies28.K28Q008.datum100.exponent
    Elkies28.K28Q008.datum098.root Elkies28.K28Q008.datum099.root Elkies28.K28Q008.datum100.root
    20715 20716 20717
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum098 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum098 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum098 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum099 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum099 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum099 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum100 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum100 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum100 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20717, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137107) =
      [(20715, 2), (20716, 2), (20717, 2)])

/-- Fully split scalar CSR row 137108, above 233683. -/
theorem row_137108 : ordinaryPi (FullData.A.row (137108 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 233683) := ⟨Elkies28.K28Q008.datum104.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137108 : Fin 149155) 233683
    Elkies28.K28Q008.datum104.translatedRoot Elkies28.K28Q008.datum105.translatedRoot Elkies28.K28Q008.datum106.translatedRoot
    Elkies28.K28Q008.datum104.exponent Elkies28.K28Q008.datum105.exponent Elkies28.K28Q008.datum106.exponent
    Elkies28.K28Q008.datum104.root Elkies28.K28Q008.datum105.root Elkies28.K28Q008.datum106.root
    20721 20722 20723
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum104 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum104 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum104 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum105 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum105 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum105 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum106 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum106 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum106 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20723, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137108) =
      [(20721, 2), (20722, 2), (20723, 2)])

/-- Fully split scalar CSR row 137109, above 233687. -/
theorem row_137109 : ordinaryPi (FullData.A.row (137109 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 233687) := ⟨Elkies28.K28Q008.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137109 : Fin 149155) 233687
    Elkies28.K28Q008.datum107.translatedRoot Elkies28.K28Q008.datum108.translatedRoot Elkies28.K28Q008.datum109.translatedRoot
    Elkies28.K28Q008.datum107.exponent Elkies28.K28Q008.datum108.exponent Elkies28.K28Q008.datum109.exponent
    Elkies28.K28Q008.datum107.root Elkies28.K28Q008.datum108.root Elkies28.K28Q008.datum109.root
    20724 20725 20726
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum107 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum107 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum107 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum108 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum108 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum108 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum109 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum109 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum109 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20726, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137109) =
      [(20724, 2), (20725, 2), (20726, 2)])

/-- Fully split scalar CSR row 137110, above 233993. -/
theorem row_137110 : ordinaryPi (FullData.A.row (137110 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 233993) := ⟨Elkies28.K28Q008.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137110 : Fin 149155) 233993
    Elkies28.K28Q008.datum122.translatedRoot Elkies28.K28Q008.datum123.translatedRoot Elkies28.K28Q008.datum124.translatedRoot
    Elkies28.K28Q008.datum122.exponent Elkies28.K28Q008.datum123.exponent Elkies28.K28Q008.datum124.exponent
    Elkies28.K28Q008.datum122.root Elkies28.K28Q008.datum123.root Elkies28.K28Q008.datum124.root
    20739 20740 20741
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum122 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum122 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum122 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum123 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum123 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum123 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum124 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum124 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum124 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20741, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137110) =
      [(20739, 2), (20740, 2), (20741, 2)])

/-- Fully split scalar CSR row 137111, above 234103. -/
theorem row_137111 : ordinaryPi (FullData.A.row (137111 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 234103) := ⟨Elkies28.K28Q008.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137111 : Fin 149155) 234103
    Elkies28.K28Q008.datum131.translatedRoot Elkies28.K28Q008.datum132.translatedRoot Elkies28.K28Q008.datum133.translatedRoot
    Elkies28.K28Q008.datum131.exponent Elkies28.K28Q008.datum132.exponent Elkies28.K28Q008.datum133.exponent
    Elkies28.K28Q008.datum131.root Elkies28.K28Q008.datum132.root Elkies28.K28Q008.datum133.root
    20748 20749 20750
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum131 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum131 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum131 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum132 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum132 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum132 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20749, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum133 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum133 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum133 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20750, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137111) =
      [(20748, 2), (20749, 2), (20750, 2)])

/-- Fully split scalar CSR row 137112, above 234131. -/
theorem row_137112 : ordinaryPi (FullData.A.row (137112 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 234131) := ⟨Elkies28.K28Q008.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137112 : Fin 149155) 234131
    Elkies28.K28Q008.datum135.translatedRoot Elkies28.K28Q008.datum136.translatedRoot Elkies28.K28Q008.datum137.translatedRoot
    Elkies28.K28Q008.datum135.exponent Elkies28.K28Q008.datum136.exponent Elkies28.K28Q008.datum137.exponent
    Elkies28.K28Q008.datum135.root Elkies28.K28Q008.datum136.root Elkies28.K28Q008.datum137.root
    20752 20753 20754
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum135 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum135 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum135 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum136 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum136 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum136 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum137 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum137 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum137 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20754, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137112) =
      [(20752, 2), (20753, 2), (20754, 2)])

/-- Fully split scalar CSR row 137113, above 234149. -/
theorem row_137113 : ordinaryPi (FullData.A.row (137113 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 234149) := ⟨Elkies28.K28Q008.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137113 : Fin 149155) 234149
    Elkies28.K28Q008.datum138.translatedRoot Elkies28.K28Q008.datum139.translatedRoot Elkies28.K28Q008.datum140.translatedRoot
    Elkies28.K28Q008.datum138.exponent Elkies28.K28Q008.datum139.exponent Elkies28.K28Q008.datum140.exponent
    Elkies28.K28Q008.datum138.root Elkies28.K28Q008.datum139.root Elkies28.K28Q008.datum140.root
    20755 20756 20757
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum138 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum138 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum138 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum139 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum139 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum139 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum140 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum140 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum140 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20757, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137113) =
      [(20755, 2), (20756, 2), (20757, 2)])

/-- Fully split scalar CSR row 137114, above 234203. -/
theorem row_137114 : ordinaryPi (FullData.A.row (137114 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 234203) := ⟨Elkies28.K28Q008.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137114 : Fin 149155) 234203
    Elkies28.K28Q008.datum144.translatedRoot Elkies28.K28Q008.datum145.translatedRoot Elkies28.K28Q008.datum146.translatedRoot
    Elkies28.K28Q008.datum144.exponent Elkies28.K28Q008.datum145.exponent Elkies28.K28Q008.datum146.exponent
    Elkies28.K28Q008.datum144.root Elkies28.K28Q008.datum145.root Elkies28.K28Q008.datum146.root
    20761 20762 20763
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum144 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum144 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum144 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum145 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum145 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum145 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum146 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum146 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum146 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20763, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137114) =
      [(20761, 2), (20762, 2), (20763, 2)])

/-- Fully split scalar CSR row 137115, above 234271. -/
theorem row_137115 : ordinaryPi (FullData.A.row (137115 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 234271) := ⟨Elkies28.K28Q008.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137115 : Fin 149155) 234271
    Elkies28.K28Q008.datum149.translatedRoot Elkies28.K28Q008.datum150.translatedRoot Elkies28.K28Q008.datum151.translatedRoot
    Elkies28.K28Q008.datum149.exponent Elkies28.K28Q008.datum150.exponent Elkies28.K28Q008.datum151.exponent
    Elkies28.K28Q008.datum149.root Elkies28.K28Q008.datum150.root Elkies28.K28Q008.datum151.root
    20766 20767 20768
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum149 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum149 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum149 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum150 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum150 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum150 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20767, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum151 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum151 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum151 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20768, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137115) =
      [(20766, 2), (20767, 2), (20768, 2)])

/-- Fully split scalar CSR row 137116, above 234317. -/
theorem row_137116 : ordinaryPi (FullData.A.row (137116 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 234317) := ⟨Elkies28.K28Q008.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137116 : Fin 149155) 234317
    Elkies28.K28Q008.datum153.translatedRoot Elkies28.K28Q008.datum154.translatedRoot Elkies28.K28Q008.datum155.translatedRoot
    Elkies28.K28Q008.datum153.exponent Elkies28.K28Q008.datum154.exponent Elkies28.K28Q008.datum155.exponent
    Elkies28.K28Q008.datum153.root Elkies28.K28Q008.datum154.root Elkies28.K28Q008.datum155.root
    20770 20771 20772
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum153 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum153 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum153 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum154 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum154 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum154 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20771, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum155 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum155 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum155 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20772, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137116) =
      [(20770, 2), (20771, 2), (20772, 2)])

/-- Fully split scalar CSR row 137117, above 234343. -/
theorem row_137117 : ordinaryPi (FullData.A.row (137117 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 234343) := ⟨Elkies28.K28Q008.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137117 : Fin 149155) 234343
    Elkies28.K28Q008.datum159.translatedRoot Elkies28.K28Q008.datum160.translatedRoot Elkies28.K28Q008.datum161.translatedRoot
    Elkies28.K28Q008.datum159.exponent Elkies28.K28Q008.datum160.exponent Elkies28.K28Q008.datum161.exponent
    Elkies28.K28Q008.datum159.root Elkies28.K28Q008.datum160.root Elkies28.K28Q008.datum161.root
    20776 20777 20778
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum159 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum159 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum159 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum160 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum160 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum160 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum161 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum161 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum161 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20778, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137117) =
      [(20776, 2), (20777, 2), (20778, 2)])

/-- Fully split scalar CSR row 137118, above 234431. -/
theorem row_137118 : ordinaryPi (FullData.A.row (137118 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 234431) := ⟨Elkies28.K28Q008.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137118 : Fin 149155) 234431
    Elkies28.K28Q008.datum163.translatedRoot Elkies28.K28Q008.datum164.translatedRoot Elkies28.K28Q008.datum165.translatedRoot
    Elkies28.K28Q008.datum163.exponent Elkies28.K28Q008.datum164.exponent Elkies28.K28Q008.datum165.exponent
    Elkies28.K28Q008.datum163.root Elkies28.K28Q008.datum164.root Elkies28.K28Q008.datum165.root
    20780 20781 20782
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum163 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum163 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum163 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum164 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum164 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum164 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum165 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum165 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum165 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20782, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137118) =
      [(20780, 2), (20781, 2), (20782, 2)])

/-- Fully split scalar CSR row 137119, above 234461. -/
theorem row_137119 : ordinaryPi (FullData.A.row (137119 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 234461) := ⟨Elkies28.K28Q008.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137119 : Fin 149155) 234461
    Elkies28.K28Q008.datum167.translatedRoot Elkies28.K28Q008.datum168.translatedRoot Elkies28.K28Q008.datum169.translatedRoot
    Elkies28.K28Q008.datum167.exponent Elkies28.K28Q008.datum168.exponent Elkies28.K28Q008.datum169.exponent
    Elkies28.K28Q008.datum167.root Elkies28.K28Q008.datum168.root Elkies28.K28Q008.datum169.root
    20784 20785 20786
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum167 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum167 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum167 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20784, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum168 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum168 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum168 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum169 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum169 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum169 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20786, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137119) =
      [(20784, 2), (20785, 2), (20786, 2)])

/-- Fully split scalar CSR row 137120, above 234529. -/
theorem row_137120 : ordinaryPi (FullData.A.row (137120 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 234529) := ⟨Elkies28.K28Q008.datum175.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137120 : Fin 149155) 234529
    Elkies28.K28Q008.datum175.translatedRoot Elkies28.K28Q008.datum176.translatedRoot Elkies28.K28Q008.datum177.translatedRoot
    Elkies28.K28Q008.datum175.exponent Elkies28.K28Q008.datum176.exponent Elkies28.K28Q008.datum177.exponent
    Elkies28.K28Q008.datum175.root Elkies28.K28Q008.datum176.root Elkies28.K28Q008.datum177.root
    20792 20793 20794
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum175 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum175 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum175 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum176 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum176 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum176 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum177 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum177 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum177 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20794, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137120) =
      [(20792, 2), (20793, 2), (20794, 2)])

/-- Fully split scalar CSR row 137121, above 234613. -/
theorem row_137121 : ordinaryPi (FullData.A.row (137121 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 234613) := ⟨Elkies28.K28Q008.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137121 : Fin 149155) 234613
    Elkies28.K28Q008.datum182.translatedRoot Elkies28.K28Q008.datum183.translatedRoot Elkies28.K28Q008.datum184.translatedRoot
    Elkies28.K28Q008.datum182.exponent Elkies28.K28Q008.datum183.exponent Elkies28.K28Q008.datum184.exponent
    Elkies28.K28Q008.datum182.root Elkies28.K28Q008.datum183.root Elkies28.K28Q008.datum184.root
    20799 20800 20801
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum182 ∈ Elkies28.K28C103.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum182 ∈ Elkies28.K28T00N012.rawData := by
        rw [Elkies28.K28T00N012.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum182 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum183 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum183 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum183 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum184 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum184 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum184 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20801, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137121) =
      [(20799, 2), (20800, 2), (20801, 2)])

/-- Fully split scalar CSR row 137122, above 234629. -/
theorem row_137122 : ordinaryPi (FullData.A.row (137122 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 234629) := ⟨Elkies28.K28Q008.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137122 : Fin 149155) 234629
    Elkies28.K28Q008.datum185.translatedRoot Elkies28.K28Q008.datum186.translatedRoot Elkies28.K28Q008.datum187.translatedRoot
    Elkies28.K28Q008.datum185.exponent Elkies28.K28Q008.datum186.exponent Elkies28.K28Q008.datum187.exponent
    Elkies28.K28Q008.datum185.root Elkies28.K28Q008.datum186.root Elkies28.K28Q008.datum187.root
    20802 20803 20804
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum185 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum185 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum185 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum186 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum186 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum186 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20803, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum187 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum187 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum187 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20804, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137122) =
      [(20802, 2), (20803, 2), (20804, 2)])

/-- Fully split scalar CSR row 137123, above 234673. -/
theorem row_137123 : ordinaryPi (FullData.A.row (137123 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 234673) := ⟨Elkies28.K28Q008.datum189.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137123 : Fin 149155) 234673
    Elkies28.K28Q008.datum189.translatedRoot Elkies28.K28Q008.datum190.translatedRoot Elkies28.K28Q008.datum191.translatedRoot
    Elkies28.K28Q008.datum189.exponent Elkies28.K28Q008.datum190.exponent Elkies28.K28Q008.datum191.exponent
    Elkies28.K28Q008.datum189.root Elkies28.K28Q008.datum190.root Elkies28.K28Q008.datum191.root
    20806 20807 20808
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum189 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum189 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum189 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum190 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum190 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum190 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum191 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum191 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum191 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20808, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137123) =
      [(20806, 2), (20807, 2), (20808, 2)])

/-- Fully split scalar CSR row 137124, above 234713. -/
theorem row_137124 : ordinaryPi (FullData.A.row (137124 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 234713) := ⟨Elkies28.K28Q008.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137124 : Fin 149155) 234713
    Elkies28.K28Q008.datum193.translatedRoot Elkies28.K28Q008.datum194.translatedRoot Elkies28.K28Q008.datum195.translatedRoot
    Elkies28.K28Q008.datum193.exponent Elkies28.K28Q008.datum194.exponent Elkies28.K28Q008.datum195.exponent
    Elkies28.K28Q008.datum193.root Elkies28.K28Q008.datum194.root Elkies28.K28Q008.datum195.root
    20810 20811 20812
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum193 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum193 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum193 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20810, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum194 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum194 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum194 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum195 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum195 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum195 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20812, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137124) =
      [(20810, 2), (20811, 2), (20812, 2)])

/-- Fully split scalar CSR row 137125, above 234743. -/
theorem row_137125 : ordinaryPi (FullData.A.row (137125 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 234743) := ⟨Elkies28.K28Q008.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137125 : Fin 149155) 234743
    Elkies28.K28Q008.datum197.translatedRoot Elkies28.K28Q008.datum198.translatedRoot Elkies28.K28Q008.datum199.translatedRoot
    Elkies28.K28Q008.datum197.exponent Elkies28.K28Q008.datum198.exponent Elkies28.K28Q008.datum199.exponent
    Elkies28.K28Q008.datum197.root Elkies28.K28Q008.datum198.root Elkies28.K28Q008.datum199.root
    20814 20815 20816
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum197 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum197 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum197 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum198 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum198 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum198 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20815, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum199 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum199 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum199 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20816, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137125) =
      [(20814, 2), (20815, 2), (20816, 2)])

/-- Fully split scalar CSR row 137126, above 234769. -/
theorem row_137126 : ordinaryPi (FullData.A.row (137126 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 234769) := ⟨Elkies28.K28Q008.datum201.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137126 : Fin 149155) 234769
    Elkies28.K28Q008.datum201.translatedRoot Elkies28.K28Q008.datum202.translatedRoot Elkies28.K28Q008.datum203.translatedRoot
    Elkies28.K28Q008.datum201.exponent Elkies28.K28Q008.datum202.exponent Elkies28.K28Q008.datum203.exponent
    Elkies28.K28Q008.datum201.root Elkies28.K28Q008.datum202.root Elkies28.K28Q008.datum203.root
    20818 20819 20820
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum201 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum201 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum201 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum202 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum202 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum202 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum203 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum203 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum203 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20820, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137126) =
      [(20818, 2), (20819, 2), (20820, 2)])

/-- Fully split scalar CSR row 137127, above 234781. -/
theorem row_137127 : ordinaryPi (FullData.A.row (137127 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 234781) := ⟨Elkies28.K28Q008.datum204.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137127 : Fin 149155) 234781
    Elkies28.K28Q008.datum204.translatedRoot Elkies28.K28Q008.datum205.translatedRoot Elkies28.K28Q008.datum206.translatedRoot
    Elkies28.K28Q008.datum204.exponent Elkies28.K28Q008.datum205.exponent Elkies28.K28Q008.datum206.exponent
    Elkies28.K28Q008.datum204.root Elkies28.K28Q008.datum205.root Elkies28.K28Q008.datum206.root
    20821 20822 20823
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum204 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum204 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum204 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20821, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum205 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum205 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum205 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum206 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum206 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum206 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20823, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137127) =
      [(20821, 2), (20822, 2), (20823, 2)])

/-- Fully split scalar CSR row 137128, above 234799. -/
theorem row_137128 : ordinaryPi (FullData.A.row (137128 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 234799) := ⟨Elkies28.K28Q008.datum207.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137128 : Fin 149155) 234799
    Elkies28.K28Q008.datum207.translatedRoot Elkies28.K28Q008.datum208.translatedRoot Elkies28.K28Q008.datum209.translatedRoot
    Elkies28.K28Q008.datum207.exponent Elkies28.K28Q008.datum208.exponent Elkies28.K28Q008.datum209.exponent
    Elkies28.K28Q008.datum207.root Elkies28.K28Q008.datum208.root Elkies28.K28Q008.datum209.root
    20824 20825 20826
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum207 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum207 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum207 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum208 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum208 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum208 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20825, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum209 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum209 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum209 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20826, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137128) =
      [(20824, 2), (20825, 2), (20826, 2)])

/-- Fully split scalar CSR row 137129, above 234833. -/
theorem row_137129 : ordinaryPi (FullData.A.row (137129 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 234833) := ⟨Elkies28.K28Q008.datum211.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137129 : Fin 149155) 234833
    Elkies28.K28Q008.datum211.translatedRoot Elkies28.K28Q008.datum212.translatedRoot Elkies28.K28Q008.datum213.translatedRoot
    Elkies28.K28Q008.datum211.exponent Elkies28.K28Q008.datum212.exponent Elkies28.K28Q008.datum213.exponent
    Elkies28.K28Q008.datum211.root Elkies28.K28Q008.datum212.root Elkies28.K28Q008.datum213.root
    20828 20829 20830
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum211 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum211 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum211 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum212 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum212 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum212 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum213 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum213 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum213 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20830, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137129) =
      [(20828, 2), (20829, 2), (20830, 2)])

/-- Fully split scalar CSR row 137130, above 234847. -/
theorem row_137130 : ordinaryPi (FullData.A.row (137130 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 234847) := ⟨Elkies28.K28Q008.datum214.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137130 : Fin 149155) 234847
    Elkies28.K28Q008.datum214.translatedRoot Elkies28.K28Q008.datum215.translatedRoot Elkies28.K28Q008.datum216.translatedRoot
    Elkies28.K28Q008.datum214.exponent Elkies28.K28Q008.datum215.exponent Elkies28.K28Q008.datum216.exponent
    Elkies28.K28Q008.datum214.root Elkies28.K28Q008.datum215.root Elkies28.K28Q008.datum216.root
    20831 20832 20833
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum214 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum214 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum214 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20831, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum215 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum215 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum215 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum216 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum216 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum216 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20833, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137130) =
      [(20831, 2), (20832, 2), (20833, 2)])

/-- Fully split scalar CSR row 137131, above 234893. -/
theorem row_137131 : ordinaryPi (FullData.A.row (137131 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 234893) := ⟨Elkies28.K28Q008.datum218.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137131 : Fin 149155) 234893
    Elkies28.K28Q008.datum218.translatedRoot Elkies28.K28Q008.datum219.translatedRoot Elkies28.K28Q008.datum220.translatedRoot
    Elkies28.K28Q008.datum218.exponent Elkies28.K28Q008.datum219.exponent Elkies28.K28Q008.datum220.exponent
    Elkies28.K28Q008.datum218.root Elkies28.K28Q008.datum219.root Elkies28.K28Q008.datum220.root
    20835 20836 20837
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum218 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum218 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum218 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum219 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum219 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum219 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum220 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum220 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum220 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20837, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137131) =
      [(20835, 2), (20836, 2), (20837, 2)])

/-- Fully split scalar CSR row 137132, above 234917. -/
theorem row_137132 : ordinaryPi (FullData.A.row (137132 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 234917) := ⟨Elkies28.K28Q008.datum221.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137132 : Fin 149155) 234917
    Elkies28.K28Q008.datum221.translatedRoot Elkies28.K28Q008.datum222.translatedRoot Elkies28.K28Q008.datum223.translatedRoot
    Elkies28.K28Q008.datum221.exponent Elkies28.K28Q008.datum222.exponent Elkies28.K28Q008.datum223.exponent
    Elkies28.K28Q008.datum221.root Elkies28.K28Q008.datum222.root Elkies28.K28Q008.datum223.root
    20838 20839 20840
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum221 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum221 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum221 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum222 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum222 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum222 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum223 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum223 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum223 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20840, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137132) =
      [(20838, 2), (20839, 2), (20840, 2)])

/-- Fully split scalar CSR row 137133, above 235003. -/
theorem row_137133 : ordinaryPi (FullData.A.row (137133 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 235003) := ⟨Elkies28.K28Q008.datum229.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137133 : Fin 149155) 235003
    Elkies28.K28Q008.datum229.translatedRoot Elkies28.K28Q008.datum230.translatedRoot Elkies28.K28Q008.datum231.translatedRoot
    Elkies28.K28Q008.datum229.exponent Elkies28.K28Q008.datum230.exponent Elkies28.K28Q008.datum231.exponent
    Elkies28.K28Q008.datum229.root Elkies28.K28Q008.datum230.root Elkies28.K28Q008.datum231.root
    20846 20847 20848
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum229 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum229 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum229 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum230 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum230 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum230 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20847, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum231 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum231 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum231 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20848, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137133) =
      [(20846, 2), (20847, 2), (20848, 2)])

/-- Fully split scalar CSR row 137134, above 235007. -/
theorem row_137134 : ordinaryPi (FullData.A.row (137134 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 235007) := ⟨Elkies28.K28Q008.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137134 : Fin 149155) 235007
    Elkies28.K28Q008.datum232.translatedRoot Elkies28.K28Q008.datum233.translatedRoot Elkies28.K28Q008.datum234.translatedRoot
    Elkies28.K28Q008.datum232.exponent Elkies28.K28Q008.datum233.exponent Elkies28.K28Q008.datum234.exponent
    Elkies28.K28Q008.datum232.root Elkies28.K28Q008.datum233.root Elkies28.K28Q008.datum234.root
    20849 20850 20851
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum232 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum232 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum232 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum233 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum233 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum233 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum234 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum234 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum234 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20851, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137134) =
      [(20849, 2), (20850, 2), (20851, 2)])

/-- Fully split scalar CSR row 137135, above 235057. -/
theorem row_137135 : ordinaryPi (FullData.A.row (137135 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 235057) := ⟨Elkies28.K28Q008.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137135 : Fin 149155) 235057
    Elkies28.K28Q008.datum236.translatedRoot Elkies28.K28Q008.datum237.translatedRoot Elkies28.K28Q008.datum238.translatedRoot
    Elkies28.K28Q008.datum236.exponent Elkies28.K28Q008.datum237.exponent Elkies28.K28Q008.datum238.exponent
    Elkies28.K28Q008.datum236.root Elkies28.K28Q008.datum237.root Elkies28.K28Q008.datum238.root
    20853 20854 20855
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum236 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum236 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum236 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum237 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum237 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum237 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum238 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum238 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum238 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20855, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137135) =
      [(20853, 2), (20854, 2), (20855, 2)])

/-- Fully split scalar CSR row 137136, above 235199. -/
theorem row_137136 : ordinaryPi (FullData.A.row (137136 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 235199) := ⟨Elkies28.K28Q008.datum244.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137136 : Fin 149155) 235199
    Elkies28.K28Q008.datum244.translatedRoot Elkies28.K28Q008.datum245.translatedRoot Elkies28.K28Q008.datum246.translatedRoot
    Elkies28.K28Q008.datum244.exponent Elkies28.K28Q008.datum245.exponent Elkies28.K28Q008.datum246.exponent
    Elkies28.K28Q008.datum244.root Elkies28.K28Q008.datum245.root Elkies28.K28Q008.datum246.root
    20861 20862 20863
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum244 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum244 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum244 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum245 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum245 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum245 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum246 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum246 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum246 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20863, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137136) =
      [(20861, 2), (20862, 2), (20863, 2)])

/-- Fully split scalar CSR row 137137, above 235273. -/
theorem row_137137 : ordinaryPi (FullData.A.row (137137 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 235273) := ⟨Elkies28.K28Q008.datum250.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137137 : Fin 149155) 235273
    Elkies28.K28Q008.datum250.translatedRoot Elkies28.K28Q008.datum251.translatedRoot Elkies28.K28Q008.datum252.translatedRoot
    Elkies28.K28Q008.datum250.exponent Elkies28.K28Q008.datum251.exponent Elkies28.K28Q008.datum252.exponent
    Elkies28.K28Q008.datum250.root Elkies28.K28Q008.datum251.root Elkies28.K28Q008.datum252.root
    20867 20868 20869
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum250 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum250 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum250 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum251 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum251 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum251 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum252 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum252 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum252 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20869, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137137) =
      [(20867, 2), (20868, 2), (20869, 2)])

/-- Fully split scalar CSR row 137138, above 235489. -/
theorem row_137138 : ordinaryPi (FullData.A.row (137138 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 235489) := ⟨Elkies28.K28Q008.datum260.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137138 : Fin 149155) 235489
    Elkies28.K28Q008.datum260.translatedRoot Elkies28.K28Q008.datum261.translatedRoot Elkies28.K28Q008.datum262.translatedRoot
    Elkies28.K28Q008.datum260.exponent Elkies28.K28Q008.datum261.exponent Elkies28.K28Q008.datum262.exponent
    Elkies28.K28Q008.datum260.root Elkies28.K28Q008.datum261.root Elkies28.K28Q008.datum262.root
    20877 20878 20879
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum260 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum260 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum260 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20877, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum261 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum261 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum261 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum262 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum262 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum262 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20879, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137138) =
      [(20877, 2), (20878, 2), (20879, 2)])

/-- Fully split scalar CSR row 137139, above 235607. -/
theorem row_137139 : ordinaryPi (FullData.A.row (137139 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 235607) := ⟨Elkies28.K28Q008.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137139 : Fin 149155) 235607
    Elkies28.K28Q008.datum266.translatedRoot Elkies28.K28Q008.datum267.translatedRoot Elkies28.K28Q008.datum268.translatedRoot
    Elkies28.K28Q008.datum266.exponent Elkies28.K28Q008.datum267.exponent Elkies28.K28Q008.datum268.exponent
    Elkies28.K28Q008.datum266.root Elkies28.K28Q008.datum267.root Elkies28.K28Q008.datum268.root
    20883 20884 20885
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum266 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum266 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum266 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20883, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum267 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum267 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum267 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20884, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum268 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum268 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum268 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20885, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137139) =
      [(20883, 2), (20884, 2), (20885, 2)])

/-- Fully split scalar CSR row 137140, above 235663. -/
theorem row_137140 : ordinaryPi (FullData.A.row (137140 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 235663) := ⟨Elkies28.K28Q008.datum270.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137140 : Fin 149155) 235663
    Elkies28.K28Q008.datum270.translatedRoot Elkies28.K28Q008.datum271.translatedRoot Elkies28.K28Q008.datum272.translatedRoot
    Elkies28.K28Q008.datum270.exponent Elkies28.K28Q008.datum271.exponent Elkies28.K28Q008.datum272.exponent
    Elkies28.K28Q008.datum270.root Elkies28.K28Q008.datum271.root Elkies28.K28Q008.datum272.root
    20887 20888 20889
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum270 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum270 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum270 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20887, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum271 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum271 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum271 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum272 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum272 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum272 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20889, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137140) =
      [(20887, 2), (20888, 2), (20889, 2)])

/-- Fully split scalar CSR row 137141, above 235673. -/
theorem row_137141 : ordinaryPi (FullData.A.row (137141 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 235673) := ⟨Elkies28.K28Q008.datum273.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137141 : Fin 149155) 235673
    Elkies28.K28Q008.datum273.translatedRoot Elkies28.K28Q008.datum274.translatedRoot Elkies28.K28Q008.datum275.translatedRoot
    Elkies28.K28Q008.datum273.exponent Elkies28.K28Q008.datum274.exponent Elkies28.K28Q008.datum275.exponent
    Elkies28.K28Q008.datum273.root Elkies28.K28Q008.datum274.root Elkies28.K28Q008.datum275.root
    20890 20891 20892
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum273 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum273 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum273 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum274 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum274 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum274 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum275 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum275 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum275 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20892, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137141) =
      [(20890, 2), (20891, 2), (20892, 2)])

/-- Fully split scalar CSR row 137142, above 235747. -/
theorem row_137142 : ordinaryPi (FullData.A.row (137142 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 235747) := ⟨Elkies28.K28Q008.datum279.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137142 : Fin 149155) 235747
    Elkies28.K28Q008.datum279.translatedRoot Elkies28.K28Q008.datum280.translatedRoot Elkies28.K28Q008.datum281.translatedRoot
    Elkies28.K28Q008.datum279.exponent Elkies28.K28Q008.datum280.exponent Elkies28.K28Q008.datum281.exponent
    Elkies28.K28Q008.datum279.root Elkies28.K28Q008.datum280.root Elkies28.K28Q008.datum281.root
    20896 20897 20898
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum279 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum279 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum279 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20896, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum280 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum280 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum280 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum281 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum281 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum281 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20898, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137142) =
      [(20896, 2), (20897, 2), (20898, 2)])

/-- Fully split scalar CSR row 137143, above 235789. -/
theorem row_137143 : ordinaryPi (FullData.A.row (137143 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 235789) := ⟨Elkies28.K28Q008.datum285.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137143 : Fin 149155) 235789
    Elkies28.K28Q008.datum285.translatedRoot Elkies28.K28Q008.datum286.translatedRoot Elkies28.K28Q008.datum287.translatedRoot
    Elkies28.K28Q008.datum285.exponent Elkies28.K28Q008.datum286.exponent Elkies28.K28Q008.datum287.exponent
    Elkies28.K28Q008.datum285.root Elkies28.K28Q008.datum286.root Elkies28.K28Q008.datum287.root
    20902 20903 20904
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum285 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum285 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum285 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20902, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum286 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum286 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum286 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum287 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum287 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum287 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20904, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137143) =
      [(20902, 2), (20903, 2), (20904, 2)])

/-- Fully split scalar CSR row 137144, above 235811. -/
theorem row_137144 : ordinaryPi (FullData.A.row (137144 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 235811) := ⟨Elkies28.K28Q008.datum288.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137144 : Fin 149155) 235811
    Elkies28.K28Q008.datum288.translatedRoot Elkies28.K28Q008.datum289.translatedRoot Elkies28.K28Q008.datum290.translatedRoot
    Elkies28.K28Q008.datum288.exponent Elkies28.K28Q008.datum289.exponent Elkies28.K28Q008.datum290.exponent
    Elkies28.K28Q008.datum288.root Elkies28.K28Q008.datum289.root Elkies28.K28Q008.datum290.root
    20905 20906 20907
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum288 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum288 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum288 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum289 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum289 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum289 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20906, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum290 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum290 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum290 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20907, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137144) =
      [(20905, 2), (20906, 2), (20907, 2)])

/-- Fully split scalar CSR row 137145, above 235877. -/
theorem row_137145 : ordinaryPi (FullData.A.row (137145 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 235877) := ⟨Elkies28.K28Q008.datum294.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137145 : Fin 149155) 235877
    Elkies28.K28Q008.datum294.translatedRoot Elkies28.K28Q008.datum295.translatedRoot Elkies28.K28Q008.datum296.translatedRoot
    Elkies28.K28Q008.datum294.exponent Elkies28.K28Q008.datum295.exponent Elkies28.K28Q008.datum296.exponent
    Elkies28.K28Q008.datum294.root Elkies28.K28Q008.datum295.root Elkies28.K28Q008.datum296.root
    20911 20912 20913
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum294 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum294 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum294 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum295 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum295 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum295 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum296 ∈ Elkies28.K28C104.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum296 ∈ Elkies28.K28T00N013.rawData := by
        rw [Elkies28.K28T00N013.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum296 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨20913, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137145) =
      [(20911, 2), (20912, 2), (20913, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
