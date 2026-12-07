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
/-- Fully split scalar CSR row 147046, above 1024523. -/
theorem row_147046 : ordinaryPi (FullData.A.row (147046 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1024523) := ⟨Elkies28.K28Z032.datum792.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147046 : Fin 149155) 1024523
    Elkies28.K28Z032.datum792.translatedRoot Elkies28.K28Z032.datum793.translatedRoot Elkies28.K28Z032.datum794.translatedRoot
    Elkies28.K28Z032.datum792.exponent Elkies28.K28Z032.datum793.exponent Elkies28.K28Z032.datum794.exponent
    Elkies28.K28Z032.datum792.root Elkies28.K28Z032.datum793.root Elkies28.K28Z032.datum794.root
    80209 80210 80211
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum792 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum792 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum792 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum793 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum793 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum793 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum794 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum794 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum794 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum794 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum794 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80211, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147046) =
      [(80209, 2), (80210, 2), (80211, 2)])

/-- Fully split scalar CSR row 147047, above 1024559. -/
theorem row_147047 : ordinaryPi (FullData.A.row (147047 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1024559) := ⟨Elkies28.K28Z032.datum796.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147047 : Fin 149155) 1024559
    Elkies28.K28Z032.datum796.translatedRoot Elkies28.K28Z032.datum797.translatedRoot Elkies28.K28Z032.datum798.translatedRoot
    Elkies28.K28Z032.datum796.exponent Elkies28.K28Z032.datum797.exponent Elkies28.K28Z032.datum798.exponent
    Elkies28.K28Z032.datum796.root Elkies28.K28Z032.datum797.root Elkies28.K28Z032.datum798.root
    80213 80214 80215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum796 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum796 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum796 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum797 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum797 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum797 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum798 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum798 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum798 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147047) =
      [(80213, 2), (80214, 2), (80215, 2)])

/-- Fully split scalar CSR row 147048, above 1024577. -/
theorem row_147048 : ordinaryPi (FullData.A.row (147048 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1024577) := ⟨Elkies28.K28Z032.datum799.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147048 : Fin 149155) 1024577
    Elkies28.K28Z032.datum799.translatedRoot Elkies28.K28Z032.datum800.translatedRoot Elkies28.K28Z032.datum801.translatedRoot
    Elkies28.K28Z032.datum799.exponent Elkies28.K28Z032.datum800.exponent Elkies28.K28Z032.datum801.exponent
    Elkies28.K28Z032.datum799.root Elkies28.K28Z032.datum800.root Elkies28.K28Z032.datum801.root
    80216 80217 80218
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum799 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum799 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum799 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum799 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum799 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum800 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum800 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum800 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum800 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum800 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum801 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum801 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum801 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum801 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum801 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80218, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147048) =
      [(80216, 2), (80217, 2), (80218, 2)])

/-- Fully split scalar CSR row 147049, above 1024589. -/
theorem row_147049 : ordinaryPi (FullData.A.row (147049 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1024589) := ⟨Elkies28.K28Z032.datum803.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147049 : Fin 149155) 1024589
    Elkies28.K28Z032.datum803.translatedRoot Elkies28.K28Z032.datum804.translatedRoot Elkies28.K28Z032.datum805.translatedRoot
    Elkies28.K28Z032.datum803.exponent Elkies28.K28Z032.datum804.exponent Elkies28.K28Z032.datum805.exponent
    Elkies28.K28Z032.datum803.root Elkies28.K28Z032.datum804.root Elkies28.K28Z032.datum805.root
    80220 80221 80222
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum803 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum803 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum803 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum803 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum803 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum804 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum804 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum804 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum805 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum805 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum805 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80222, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147049) =
      [(80220, 2), (80221, 2), (80222, 2)])

/-- Fully split scalar CSR row 147050, above 1024697. -/
theorem row_147050 : ordinaryPi (FullData.A.row (147050 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1024697) := ⟨Elkies28.K28Z032.datum809.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147050 : Fin 149155) 1024697
    Elkies28.K28Z032.datum809.translatedRoot Elkies28.K28Z032.datum810.translatedRoot Elkies28.K28Z032.datum811.translatedRoot
    Elkies28.K28Z032.datum809.exponent Elkies28.K28Z032.datum810.exponent Elkies28.K28Z032.datum811.exponent
    Elkies28.K28Z032.datum809.root Elkies28.K28Z032.datum810.root Elkies28.K28Z032.datum811.root
    80226 80227 80228
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum809 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum809 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum809 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum809 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum809 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum810 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum810 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum810 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum810 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum810 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum811 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum811 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum811 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum811 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum811 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80228, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147050) =
      [(80226, 2), (80227, 2), (80228, 2)])

/-- Fully split scalar CSR row 147051, above 1024951. -/
theorem row_147051 : ordinaryPi (FullData.A.row (147051 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1024951) := ⟨Elkies28.K28Z032.datum827.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147051 : Fin 149155) 1024951
    Elkies28.K28Z032.datum827.translatedRoot Elkies28.K28Z032.datum828.translatedRoot Elkies28.K28Z032.datum829.translatedRoot
    Elkies28.K28Z032.datum827.exponent Elkies28.K28Z032.datum828.exponent Elkies28.K28Z032.datum829.exponent
    Elkies28.K28Z032.datum827.root Elkies28.K28Z032.datum828.root Elkies28.K28Z032.datum829.root
    80244 80245 80246
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum827 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum827 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum827 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum827 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum827 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum828 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum828 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum828 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum829 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum829 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum829 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum829 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum829 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80246, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147051) =
      [(80244, 2), (80245, 2), (80246, 2)])

/-- Fully split scalar CSR row 147052, above 1025009. -/
theorem row_147052 : ordinaryPi (FullData.A.row (147052 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1025009) := ⟨Elkies28.K28Z032.datum832.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147052 : Fin 149155) 1025009
    Elkies28.K28Z032.datum832.translatedRoot Elkies28.K28Z032.datum833.translatedRoot Elkies28.K28Z032.datum834.translatedRoot
    Elkies28.K28Z032.datum832.exponent Elkies28.K28Z032.datum833.exponent Elkies28.K28Z032.datum834.exponent
    Elkies28.K28Z032.datum832.root Elkies28.K28Z032.datum833.root Elkies28.K28Z032.datum834.root
    80249 80250 80251
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum832 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum832 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum832 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum833 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum833 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum833 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80250, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum834 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum834 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum834 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum834 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum834 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80251, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147052) =
      [(80249, 2), (80250, 2), (80251, 2)])

/-- Fully split scalar CSR row 147053, above 1025113. -/
theorem row_147053 : ordinaryPi (FullData.A.row (147053 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1025113) := ⟨Elkies28.K28Z032.datum839.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147053 : Fin 149155) 1025113
    Elkies28.K28Z032.datum839.translatedRoot Elkies28.K28Z032.datum840.translatedRoot Elkies28.K28Z032.datum841.translatedRoot
    Elkies28.K28Z032.datum839.exponent Elkies28.K28Z032.datum840.exponent Elkies28.K28Z032.datum841.exponent
    Elkies28.K28Z032.datum839.root Elkies28.K28Z032.datum840.root Elkies28.K28Z032.datum841.root
    80256 80257 80258
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum839 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum839 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum839 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum839 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum839 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum840 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum840 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum840 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum840 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum840 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80257, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum841 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum841 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum841 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum841 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum841 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80258, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147053) =
      [(80256, 2), (80257, 2), (80258, 2)])

/-- Fully split scalar CSR row 147054, above 1025203. -/
theorem row_147054 : ordinaryPi (FullData.A.row (147054 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1025203) := ⟨Elkies28.K28Z032.datum847.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147054 : Fin 149155) 1025203
    Elkies28.K28Z032.datum847.translatedRoot Elkies28.K28Z032.datum848.translatedRoot Elkies28.K28Z032.datum849.translatedRoot
    Elkies28.K28Z032.datum847.exponent Elkies28.K28Z032.datum848.exponent Elkies28.K28Z032.datum849.exponent
    Elkies28.K28Z032.datum847.root Elkies28.K28Z032.datum848.root Elkies28.K28Z032.datum849.root
    80264 80265 80266
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum847 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum847 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum847 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum848 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum848 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum848 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum849 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum849 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum849 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80266, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147054) =
      [(80264, 2), (80265, 2), (80266, 2)])

/-- Fully split scalar CSR row 147055, above 1025239. -/
theorem row_147055 : ordinaryPi (FullData.A.row (147055 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1025239) := ⟨Elkies28.K28Z032.datum851.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147055 : Fin 149155) 1025239
    Elkies28.K28Z032.datum851.translatedRoot Elkies28.K28Z032.datum852.translatedRoot Elkies28.K28Z032.datum853.translatedRoot
    Elkies28.K28Z032.datum851.exponent Elkies28.K28Z032.datum852.exponent Elkies28.K28Z032.datum853.exponent
    Elkies28.K28Z032.datum851.root Elkies28.K28Z032.datum852.root Elkies28.K28Z032.datum853.root
    80268 80269 80270
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum851 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum851 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum851 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum851 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum851 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum852 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum852 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum852 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum852 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum852 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80269, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum853 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum853 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum853 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum853 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum853 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80270, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147055) =
      [(80268, 2), (80269, 2), (80270, 2)])

/-- Fully split scalar CSR row 147056, above 1025273. -/
theorem row_147056 : ordinaryPi (FullData.A.row (147056 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1025273) := ⟨Elkies28.K28Z032.datum856.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147056 : Fin 149155) 1025273
    Elkies28.K28Z032.datum856.translatedRoot Elkies28.K28Z032.datum857.translatedRoot Elkies28.K28Z032.datum858.translatedRoot
    Elkies28.K28Z032.datum856.exponent Elkies28.K28Z032.datum857.exponent Elkies28.K28Z032.datum858.exponent
    Elkies28.K28Z032.datum856.root Elkies28.K28Z032.datum857.root Elkies28.K28Z032.datum858.root
    80273 80274 80275
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum856 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum856 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum856 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum857 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum857 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum857 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum858 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum858 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum858 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80275, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147056) =
      [(80273, 2), (80274, 2), (80275, 2)])

/-- Fully split scalar CSR row 147057, above 1025303. -/
theorem row_147057 : ordinaryPi (FullData.A.row (147057 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1025303) := ⟨Elkies28.K28Z032.datum860.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147057 : Fin 149155) 1025303
    Elkies28.K28Z032.datum860.translatedRoot Elkies28.K28Z032.datum861.translatedRoot Elkies28.K28Z032.datum862.translatedRoot
    Elkies28.K28Z032.datum860.exponent Elkies28.K28Z032.datum861.exponent Elkies28.K28Z032.datum862.exponent
    Elkies28.K28Z032.datum860.root Elkies28.K28Z032.datum861.root Elkies28.K28Z032.datum862.root
    80277 80278 80279
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum860 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum860 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum860 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum860 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum860 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum861 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum861 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum861 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum861 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum861 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80278, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum862 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum862 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum862 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum862 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum862 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80279, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147057) =
      [(80277, 2), (80278, 2), (80279, 2)])

/-- Fully split scalar CSR row 147058, above 1025347. -/
theorem row_147058 : ordinaryPi (FullData.A.row (147058 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1025347) := ⟨Elkies28.K28Z032.datum864.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147058 : Fin 149155) 1025347
    Elkies28.K28Z032.datum864.translatedRoot Elkies28.K28Z032.datum865.translatedRoot Elkies28.K28Z032.datum866.translatedRoot
    Elkies28.K28Z032.datum864.exponent Elkies28.K28Z032.datum865.exponent Elkies28.K28Z032.datum866.exponent
    Elkies28.K28Z032.datum864.root Elkies28.K28Z032.datum865.root Elkies28.K28Z032.datum866.root
    80281 80282 80283
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum864 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum864 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum864 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum864 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum864 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum865 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum865 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum865 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum865 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum865 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum866 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum866 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum866 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum866 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum866 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80283, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147058) =
      [(80281, 2), (80282, 2), (80283, 2)])

/-- Fully split scalar CSR row 147059, above 1025407. -/
theorem row_147059 : ordinaryPi (FullData.A.row (147059 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1025407) := ⟨Elkies28.K28Z032.datum869.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147059 : Fin 149155) 1025407
    Elkies28.K28Z032.datum869.translatedRoot Elkies28.K28Z032.datum870.translatedRoot Elkies28.K28Z032.datum871.translatedRoot
    Elkies28.K28Z032.datum869.exponent Elkies28.K28Z032.datum870.exponent Elkies28.K28Z032.datum871.exponent
    Elkies28.K28Z032.datum869.root Elkies28.K28Z032.datum870.root Elkies28.K28Z032.datum871.root
    80286 80287 80288
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum869 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum869 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum869 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum869 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum869 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum870 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum870 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum870 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum870 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum870 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum871 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum871 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum871 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80288, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147059) =
      [(80286, 2), (80287, 2), (80288, 2)])

/-- Fully split scalar CSR row 147060, above 1025419. -/
theorem row_147060 : ordinaryPi (FullData.A.row (147060 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1025419) := ⟨Elkies28.K28Z032.datum872.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147060 : Fin 149155) 1025419
    Elkies28.K28Z032.datum872.translatedRoot Elkies28.K28Z032.datum873.translatedRoot Elkies28.K28Z032.datum874.translatedRoot
    Elkies28.K28Z032.datum872.exponent Elkies28.K28Z032.datum873.exponent Elkies28.K28Z032.datum874.exponent
    Elkies28.K28Z032.datum872.root Elkies28.K28Z032.datum873.root Elkies28.K28Z032.datum874.root
    80289 80290 80291
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum872 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum872 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum872 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum873 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum873 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum873 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum873 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum873 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum874 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum874 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum874 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum874 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum874 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80291, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147060) =
      [(80289, 2), (80290, 2), (80291, 2)])

/-- Fully split scalar CSR row 147061, above 1025653. -/
theorem row_147061 : ordinaryPi (FullData.A.row (147061 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1025653) := ⟨Elkies28.K28Z032.datum886.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147061 : Fin 149155) 1025653
    Elkies28.K28Z032.datum886.translatedRoot Elkies28.K28Z032.datum887.translatedRoot Elkies28.K28Z032.datum888.translatedRoot
    Elkies28.K28Z032.datum886.exponent Elkies28.K28Z032.datum887.exponent Elkies28.K28Z032.datum888.exponent
    Elkies28.K28Z032.datum886.root Elkies28.K28Z032.datum887.root Elkies28.K28Z032.datum888.root
    80303 80304 80305
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum886 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum886 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum886 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum886 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum886 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum887 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum887 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum887 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum888 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum888 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum888 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum888 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum888 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80305, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147061) =
      [(80303, 2), (80304, 2), (80305, 2)])

/-- Fully split scalar CSR row 147062, above 1025741. -/
theorem row_147062 : ordinaryPi (FullData.A.row (147062 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1025741) := ⟨Elkies28.K28Z032.datum891.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147062 : Fin 149155) 1025741
    Elkies28.K28Z032.datum891.translatedRoot Elkies28.K28Z032.datum892.translatedRoot Elkies28.K28Z032.datum893.translatedRoot
    Elkies28.K28Z032.datum891.exponent Elkies28.K28Z032.datum892.exponent Elkies28.K28Z032.datum893.exponent
    Elkies28.K28Z032.datum891.root Elkies28.K28Z032.datum892.root Elkies28.K28Z032.datum893.root
    80308 80309 80310
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum891 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum891 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum891 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum891 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum891 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum892 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum892 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum892 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum892 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum892 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum893 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum893 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum893 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80310, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147062) =
      [(80308, 2), (80309, 2), (80310, 2)])

/-- Fully split scalar CSR row 147063, above 1025839. -/
theorem row_147063 : ordinaryPi (FullData.A.row (147063 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1025839) := ⟨Elkies28.K28Z032.datum896.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147063 : Fin 149155) 1025839
    Elkies28.K28Z032.datum896.translatedRoot Elkies28.K28Z032.datum897.translatedRoot Elkies28.K28Z032.datum898.translatedRoot
    Elkies28.K28Z032.datum896.exponent Elkies28.K28Z032.datum897.exponent Elkies28.K28Z032.datum898.exponent
    Elkies28.K28Z032.datum896.root Elkies28.K28Z032.datum897.root Elkies28.K28Z032.datum898.root
    80313 80314 80315
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum896 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum896 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum896 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum896 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum896 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum897 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum897 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum897 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum898 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum898 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum898 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum898 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum898 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80315, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147063) =
      [(80313, 2), (80314, 2), (80315, 2)])

/-- Fully split scalar CSR row 147064, above 1026031. -/
theorem row_147064 : ordinaryPi (FullData.A.row (147064 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1026031) := ⟨Elkies28.K28Z032.datum908.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147064 : Fin 149155) 1026031
    Elkies28.K28Z032.datum908.translatedRoot Elkies28.K28Z032.datum909.translatedRoot Elkies28.K28Z032.datum910.translatedRoot
    Elkies28.K28Z032.datum908.exponent Elkies28.K28Z032.datum909.exponent Elkies28.K28Z032.datum910.exponent
    Elkies28.K28Z032.datum908.root Elkies28.K28Z032.datum909.root Elkies28.K28Z032.datum910.root
    80325 80326 80327
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum908 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum908 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum908 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum908 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum908 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum909 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum909 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum909 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum909 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum909 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum910 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum910 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum910 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum910 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum910 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80327, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147064) =
      [(80325, 2), (80326, 2), (80327, 2)])

/-- Fully split scalar CSR row 147065, above 1026217. -/
theorem row_147065 : ordinaryPi (FullData.A.row (147065 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1026217) := ⟨Elkies28.K28Z032.datum919.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147065 : Fin 149155) 1026217
    Elkies28.K28Z032.datum919.translatedRoot Elkies28.K28Z032.datum920.translatedRoot Elkies28.K28Z032.datum921.translatedRoot
    Elkies28.K28Z032.datum919.exponent Elkies28.K28Z032.datum920.exponent Elkies28.K28Z032.datum921.exponent
    Elkies28.K28Z032.datum919.root Elkies28.K28Z032.datum920.root Elkies28.K28Z032.datum921.root
    80336 80337 80338
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum919 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum919 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum919 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum919 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum919 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum920 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum920 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum920 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80337, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum921 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum921 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum921 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum921 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum921 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80338, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147065) =
      [(80336, 2), (80337, 2), (80338, 2)])

/-- Fully split scalar CSR row 147066, above 1026251. -/
theorem row_147066 : ordinaryPi (FullData.A.row (147066 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1026251) := ⟨Elkies28.K28Z032.datum923.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147066 : Fin 149155) 1026251
    Elkies28.K28Z032.datum923.translatedRoot Elkies28.K28Z032.datum924.translatedRoot Elkies28.K28Z032.datum925.translatedRoot
    Elkies28.K28Z032.datum923.exponent Elkies28.K28Z032.datum924.exponent Elkies28.K28Z032.datum925.exponent
    Elkies28.K28Z032.datum923.root Elkies28.K28Z032.datum924.root Elkies28.K28Z032.datum925.root
    80340 80341 80342
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum923 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum923 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum923 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum924 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum924 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum924 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum925 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum925 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum925 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80342, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147066) =
      [(80340, 2), (80341, 2), (80342, 2)])

/-- Fully split scalar CSR row 147067, above 1026253. -/
theorem row_147067 : ordinaryPi (FullData.A.row (147067 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1026253) := ⟨Elkies28.K28Z032.datum926.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147067 : Fin 149155) 1026253
    Elkies28.K28Z032.datum926.translatedRoot Elkies28.K28Z032.datum927.translatedRoot Elkies28.K28Z032.datum928.translatedRoot
    Elkies28.K28Z032.datum926.exponent Elkies28.K28Z032.datum927.exponent Elkies28.K28Z032.datum928.exponent
    Elkies28.K28Z032.datum926.root Elkies28.K28Z032.datum927.root Elkies28.K28Z032.datum928.root
    80343 80344 80345
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum926 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum926 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum926 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum926 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum926 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum927 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum927 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum927 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum927 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum927 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80344, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum928 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum928 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum928 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum928 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum928 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80345, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147067) =
      [(80343, 2), (80344, 2), (80345, 2)])

/-- Fully split scalar CSR row 147068, above 1026293. -/
theorem row_147068 : ordinaryPi (FullData.A.row (147068 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1026293) := ⟨Elkies28.K28Z032.datum930.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147068 : Fin 149155) 1026293
    Elkies28.K28Z032.datum930.translatedRoot Elkies28.K28Z032.datum931.translatedRoot Elkies28.K28Z032.datum932.translatedRoot
    Elkies28.K28Z032.datum930.exponent Elkies28.K28Z032.datum931.exponent Elkies28.K28Z032.datum932.exponent
    Elkies28.K28Z032.datum930.root Elkies28.K28Z032.datum931.root Elkies28.K28Z032.datum932.root
    80347 80348 80349
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum930 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum930 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum930 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum931 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum931 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum931 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum932 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum932 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum932 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum932 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum932 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80349, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147068) =
      [(80347, 2), (80348, 2), (80349, 2)])

/-- Fully split scalar CSR row 147069, above 1026401. -/
theorem row_147069 : ordinaryPi (FullData.A.row (147069 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1026401) := ⟨Elkies28.K28Z032.datum936.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147069 : Fin 149155) 1026401
    Elkies28.K28Z032.datum936.translatedRoot Elkies28.K28Z032.datum937.translatedRoot Elkies28.K28Z032.datum938.translatedRoot
    Elkies28.K28Z032.datum936.exponent Elkies28.K28Z032.datum937.exponent Elkies28.K28Z032.datum938.exponent
    Elkies28.K28Z032.datum936.root Elkies28.K28Z032.datum937.root Elkies28.K28Z032.datum938.root
    80353 80354 80355
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum936 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum936 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum936 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum936 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum936 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum937 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum937 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum937 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum937 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum937 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum938 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum938 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum938 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum938 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum938 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80355, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147069) =
      [(80353, 2), (80354, 2), (80355, 2)])

/-- Fully split scalar CSR row 147070, above 1026407. -/
theorem row_147070 : ordinaryPi (FullData.A.row (147070 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1026407) := ⟨Elkies28.K28Z032.datum939.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147070 : Fin 149155) 1026407
    Elkies28.K28Z032.datum939.translatedRoot Elkies28.K28Z032.datum940.translatedRoot Elkies28.K28Z032.datum941.translatedRoot
    Elkies28.K28Z032.datum939.exponent Elkies28.K28Z032.datum940.exponent Elkies28.K28Z032.datum941.exponent
    Elkies28.K28Z032.datum939.root Elkies28.K28Z032.datum940.root Elkies28.K28Z032.datum941.root
    80356 80357 80358
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum939 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum939 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum939 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum939 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum939 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum940 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum940 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum940 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum941 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum941 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum941 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80358, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147070) =
      [(80356, 2), (80357, 2), (80358, 2)])

/-- Fully split scalar CSR row 147071, above 1026439. -/
theorem row_147071 : ordinaryPi (FullData.A.row (147071 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1026439) := ⟨Elkies28.K28Z032.datum943.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147071 : Fin 149155) 1026439
    Elkies28.K28Z032.datum943.translatedRoot Elkies28.K28Z032.datum944.translatedRoot Elkies28.K28Z032.datum945.translatedRoot
    Elkies28.K28Z032.datum943.exponent Elkies28.K28Z032.datum944.exponent Elkies28.K28Z032.datum945.exponent
    Elkies28.K28Z032.datum943.root Elkies28.K28Z032.datum944.root Elkies28.K28Z032.datum945.root
    80360 80361 80362
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum943 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum943 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum943 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum944 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum944 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum944 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum944 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum944 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum945 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum945 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum945 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum945 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum945 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80362, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147071) =
      [(80360, 2), (80361, 2), (80362, 2)])

/-- Fully split scalar CSR row 147072, above 1026457. -/
theorem row_147072 : ordinaryPi (FullData.A.row (147072 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1026457) := ⟨Elkies28.K28Z032.datum946.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147072 : Fin 149155) 1026457
    Elkies28.K28Z032.datum946.translatedRoot Elkies28.K28Z032.datum947.translatedRoot Elkies28.K28Z032.datum948.translatedRoot
    Elkies28.K28Z032.datum946.exponent Elkies28.K28Z032.datum947.exponent Elkies28.K28Z032.datum948.exponent
    Elkies28.K28Z032.datum946.root Elkies28.K28Z032.datum947.root Elkies28.K28Z032.datum948.root
    80363 80364 80365
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum946 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum946 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum946 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum946 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum946 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum947 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum947 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum947 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum947 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum947 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum948 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum948 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum948 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum948 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum948 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80365, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147072) =
      [(80363, 2), (80364, 2), (80365, 2)])

/-- Fully split scalar CSR row 147073, above 1026481. -/
theorem row_147073 : ordinaryPi (FullData.A.row (147073 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1026481) := ⟨Elkies28.K28Z032.datum950.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147073 : Fin 149155) 1026481
    Elkies28.K28Z032.datum950.translatedRoot Elkies28.K28Z032.datum951.translatedRoot Elkies28.K28Z032.datum952.translatedRoot
    Elkies28.K28Z032.datum950.exponent Elkies28.K28Z032.datum951.exponent Elkies28.K28Z032.datum952.exponent
    Elkies28.K28Z032.datum950.root Elkies28.K28Z032.datum951.root Elkies28.K28Z032.datum952.root
    80367 80368 80369
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum950 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum950 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum950 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum950 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum950 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80367, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum951 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum951 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum951 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum951 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum951 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum952 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum952 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum952 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80369, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147073) =
      [(80367, 2), (80368, 2), (80369, 2)])

/-- Fully split scalar CSR row 147074, above 1026583. -/
theorem row_147074 : ordinaryPi (FullData.A.row (147074 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1026583) := ⟨Elkies28.K28Z032.datum956.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147074 : Fin 149155) 1026583
    Elkies28.K28Z032.datum956.translatedRoot Elkies28.K28Z032.datum957.translatedRoot Elkies28.K28Z032.datum958.translatedRoot
    Elkies28.K28Z032.datum956.exponent Elkies28.K28Z032.datum957.exponent Elkies28.K28Z032.datum958.exponent
    Elkies28.K28Z032.datum956.root Elkies28.K28Z032.datum957.root Elkies28.K28Z032.datum958.root
    80373 80374 80375
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum956 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum956 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum956 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum956 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum956 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum957 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum957 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum957 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum957 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum957 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum958 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum958 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum958 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum958 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum958 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80375, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147074) =
      [(80373, 2), (80374, 2), (80375, 2)])

/-- Fully split scalar CSR row 147075, above 1026673. -/
theorem row_147075 : ordinaryPi (FullData.A.row (147075 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1026673) := ⟨Elkies28.K28Z032.datum960.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147075 : Fin 149155) 1026673
    Elkies28.K28Z032.datum960.translatedRoot Elkies28.K28Z032.datum961.translatedRoot Elkies28.K28Z032.datum962.translatedRoot
    Elkies28.K28Z032.datum960.exponent Elkies28.K28Z032.datum961.exponent Elkies28.K28Z032.datum962.exponent
    Elkies28.K28Z032.datum960.root Elkies28.K28Z032.datum961.root Elkies28.K28Z032.datum962.root
    80377 80378 80379
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum960 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum960 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum960 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum960 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum960 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum961 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum961 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum961 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum962 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum962 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum962 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80379, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147075) =
      [(80377, 2), (80378, 2), (80379, 2)])

/-- Fully split scalar CSR row 147076, above 1026677. -/
theorem row_147076 : ordinaryPi (FullData.A.row (147076 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1026677) := ⟨Elkies28.K28Z032.datum963.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147076 : Fin 149155) 1026677
    Elkies28.K28Z032.datum963.translatedRoot Elkies28.K28Z032.datum964.translatedRoot Elkies28.K28Z032.datum965.translatedRoot
    Elkies28.K28Z032.datum963.exponent Elkies28.K28Z032.datum964.exponent Elkies28.K28Z032.datum965.exponent
    Elkies28.K28Z032.datum963.root Elkies28.K28Z032.datum964.root Elkies28.K28Z032.datum965.root
    80380 80381 80382
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum963 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum963 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum963 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum964 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum964 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum964 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum964 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum964 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum965 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum965 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum965 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum965 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum965 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80382, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147076) =
      [(80380, 2), (80381, 2), (80382, 2)])

/-- Fully split scalar CSR row 147077, above 1026709. -/
theorem row_147077 : ordinaryPi (FullData.A.row (147077 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1026709) := ⟨Elkies28.K28Z032.datum967.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147077 : Fin 149155) 1026709
    Elkies28.K28Z032.datum967.translatedRoot Elkies28.K28Z032.datum968.translatedRoot Elkies28.K28Z032.datum969.translatedRoot
    Elkies28.K28Z032.datum967.exponent Elkies28.K28Z032.datum968.exponent Elkies28.K28Z032.datum969.exponent
    Elkies28.K28Z032.datum967.root Elkies28.K28Z032.datum968.root Elkies28.K28Z032.datum969.root
    80384 80385 80386
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum967 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum967 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum967 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum967 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum967 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum968 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum968 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum968 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum968 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum968 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum969 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum969 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum969 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum969 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum969 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80386, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147077) =
      [(80384, 2), (80385, 2), (80386, 2)])

/-- Fully split scalar CSR row 147078, above 1026757. -/
theorem row_147078 : ordinaryPi (FullData.A.row (147078 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1026757) := ⟨Elkies28.K28Z032.datum971.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147078 : Fin 149155) 1026757
    Elkies28.K28Z032.datum971.translatedRoot Elkies28.K28Z032.datum972.translatedRoot Elkies28.K28Z032.datum973.translatedRoot
    Elkies28.K28Z032.datum971.exponent Elkies28.K28Z032.datum972.exponent Elkies28.K28Z032.datum973.exponent
    Elkies28.K28Z032.datum971.root Elkies28.K28Z032.datum972.root Elkies28.K28Z032.datum973.root
    80388 80389 80390
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum971 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum971 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum971 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum971 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum971 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80388, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum972 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum972 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum972 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum972 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum972 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum973 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum973 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum973 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum973 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum973 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80390, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147078) =
      [(80388, 2), (80389, 2), (80390, 2)])

/-- Fully split scalar CSR row 147079, above 1026761. -/
theorem row_147079 : ordinaryPi (FullData.A.row (147079 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1026761) := ⟨Elkies28.K28Z032.datum974.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147079 : Fin 149155) 1026761
    Elkies28.K28Z032.datum974.translatedRoot Elkies28.K28Z032.datum975.translatedRoot Elkies28.K28Z032.datum976.translatedRoot
    Elkies28.K28Z032.datum974.exponent Elkies28.K28Z032.datum975.exponent Elkies28.K28Z032.datum976.exponent
    Elkies28.K28Z032.datum974.root Elkies28.K28Z032.datum975.root Elkies28.K28Z032.datum976.root
    80391 80392 80393
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum974 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum974 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum974 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum974 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum974 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum975 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum975 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum975 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum975 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum975 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum976 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum976 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum976 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum976 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum976 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80393, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147079) =
      [(80391, 2), (80392, 2), (80393, 2)])

/-- Fully split scalar CSR row 147080, above 1026847. -/
theorem row_147080 : ordinaryPi (FullData.A.row (147080 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1026847) := ⟨Elkies28.K28Z032.datum980.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147080 : Fin 149155) 1026847
    Elkies28.K28Z032.datum980.translatedRoot Elkies28.K28Z032.datum981.translatedRoot Elkies28.K28Z032.datum982.translatedRoot
    Elkies28.K28Z032.datum980.exponent Elkies28.K28Z032.datum981.exponent Elkies28.K28Z032.datum982.exponent
    Elkies28.K28Z032.datum980.root Elkies28.K28Z032.datum981.root Elkies28.K28Z032.datum982.root
    80397 80398 80399
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum980 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum980 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum980 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum980 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum980 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum981 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum981 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum981 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum981 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum981 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum982 ∈ Elkies28.K28C401.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum982 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum982 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum982 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum982 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80399, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147080) =
      [(80397, 2), (80398, 2), (80399, 2)])

/-- Fully split scalar CSR row 147081, above 1026899. -/
theorem row_147081 : ordinaryPi (FullData.A.row (147081 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1026899) := ⟨Elkies28.K28Z032.datum985.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147081 : Fin 149155) 1026899
    Elkies28.K28Z032.datum985.translatedRoot Elkies28.K28Z032.datum986.translatedRoot Elkies28.K28Z032.datum987.translatedRoot
    Elkies28.K28Z032.datum985.exponent Elkies28.K28Z032.datum986.exponent Elkies28.K28Z032.datum987.exponent
    Elkies28.K28Z032.datum985.root Elkies28.K28Z032.datum986.root Elkies28.K28Z032.datum987.root
    80402 80403 80404
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum985 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum985 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum985 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum985 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum985 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum986 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum986 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum986 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum987 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum987 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum987 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80404, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147081) =
      [(80402, 2), (80403, 2), (80404, 2)])

/-- Fully split scalar CSR row 147082, above 1027003. -/
theorem row_147082 : ordinaryPi (FullData.A.row (147082 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1027003) := ⟨Elkies28.K28Z032.datum994.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147082 : Fin 149155) 1027003
    Elkies28.K28Z032.datum994.translatedRoot Elkies28.K28Z032.datum995.translatedRoot Elkies28.K28Z032.datum996.translatedRoot
    Elkies28.K28Z032.datum994.exponent Elkies28.K28Z032.datum995.exponent Elkies28.K28Z032.datum996.exponent
    Elkies28.K28Z032.datum994.root Elkies28.K28Z032.datum995.root Elkies28.K28Z032.datum996.root
    80411 80412 80413
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum994 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum994 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum994 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum995 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum995 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum995 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum995 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum995 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80412, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum996 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum996 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum996 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum996 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum996 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80413, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147082) =
      [(80411, 2), (80412, 2), (80413, 2)])

/-- Fully split scalar CSR row 147083, above 1027051. -/
theorem row_147083 : ordinaryPi (FullData.A.row (147083 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1027051) := ⟨Elkies28.K28Z032.datum999.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147083 : Fin 149155) 1027051
    Elkies28.K28Z032.datum999.translatedRoot Elkies28.K28Z033.datum000.translatedRoot Elkies28.K28Z033.datum001.translatedRoot
    Elkies28.K28Z032.datum999.exponent Elkies28.K28Z033.datum000.exponent Elkies28.K28Z033.datum001.exponent
    Elkies28.K28Z032.datum999.root Elkies28.K28Z033.datum000.root Elkies28.K28Z033.datum001.root
    80416 80417 80418
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum999 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum999 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum999 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z032.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum000 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum000 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum000 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum001 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum001 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum001 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80418, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147083) =
      [(80416, 2), (80417, 2), (80418, 2)])

/-- Fully split scalar CSR row 147084, above 1027163. -/
theorem row_147084 : ordinaryPi (FullData.A.row (147084 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1027163) := ⟨Elkies28.K28Z033.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147084 : Fin 149155) 1027163
    Elkies28.K28Z033.datum006.translatedRoot Elkies28.K28Z033.datum007.translatedRoot Elkies28.K28Z033.datum008.translatedRoot
    Elkies28.K28Z033.datum006.exponent Elkies28.K28Z033.datum007.exponent Elkies28.K28Z033.datum008.exponent
    Elkies28.K28Z033.datum006.root Elkies28.K28Z033.datum007.root Elkies28.K28Z033.datum008.root
    80423 80424 80425
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum006 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum006 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum006 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum007 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum007 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum007 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum008 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum008 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum008 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80425, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147084) =
      [(80423, 2), (80424, 2), (80425, 2)])

/-- Fully split scalar CSR row 147085, above 1027189. -/
theorem row_147085 : ordinaryPi (FullData.A.row (147085 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1027189) := ⟨Elkies28.K28Z033.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147085 : Fin 149155) 1027189
    Elkies28.K28Z033.datum009.translatedRoot Elkies28.K28Z033.datum010.translatedRoot Elkies28.K28Z033.datum011.translatedRoot
    Elkies28.K28Z033.datum009.exponent Elkies28.K28Z033.datum010.exponent Elkies28.K28Z033.datum011.exponent
    Elkies28.K28Z033.datum009.root Elkies28.K28Z033.datum010.root Elkies28.K28Z033.datum011.root
    80426 80427 80428
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum009 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum009 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum009 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum010 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum010 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum010 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum011 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum011 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum011 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80428, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147085) =
      [(80426, 2), (80427, 2), (80428, 2)])

/-- Fully split scalar CSR row 147086, above 1027199. -/
theorem row_147086 : ordinaryPi (FullData.A.row (147086 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1027199) := ⟨Elkies28.K28Z033.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147086 : Fin 149155) 1027199
    Elkies28.K28Z033.datum012.translatedRoot Elkies28.K28Z033.datum013.translatedRoot Elkies28.K28Z033.datum014.translatedRoot
    Elkies28.K28Z033.datum012.exponent Elkies28.K28Z033.datum013.exponent Elkies28.K28Z033.datum014.exponent
    Elkies28.K28Z033.datum012.root Elkies28.K28Z033.datum013.root Elkies28.K28Z033.datum014.root
    80429 80430 80431
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum012 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum012 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum012 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum013 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum013 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum013 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum014 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum014 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum014 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80431, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147086) =
      [(80429, 2), (80430, 2), (80431, 2)])

/-- Fully split scalar CSR row 147087, above 1027289. -/
theorem row_147087 : ordinaryPi (FullData.A.row (147087 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1027289) := ⟨Elkies28.K28Z033.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147087 : Fin 149155) 1027289
    Elkies28.K28Z033.datum019.translatedRoot Elkies28.K28Z033.datum020.translatedRoot Elkies28.K28Z033.datum021.translatedRoot
    Elkies28.K28Z033.datum019.exponent Elkies28.K28Z033.datum020.exponent Elkies28.K28Z033.datum021.exponent
    Elkies28.K28Z033.datum019.root Elkies28.K28Z033.datum020.root Elkies28.K28Z033.datum021.root
    80436 80437 80438
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum019 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum019 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum019 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum020 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum020 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum020 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum021 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum021 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum021 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80438, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147087) =
      [(80436, 2), (80437, 2), (80438, 2)])

/-- Fully split scalar CSR row 147088, above 1027319. -/
theorem row_147088 : ordinaryPi (FullData.A.row (147088 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1027319) := ⟨Elkies28.K28Z033.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147088 : Fin 149155) 1027319
    Elkies28.K28Z033.datum022.translatedRoot Elkies28.K28Z033.datum023.translatedRoot Elkies28.K28Z033.datum024.translatedRoot
    Elkies28.K28Z033.datum022.exponent Elkies28.K28Z033.datum023.exponent Elkies28.K28Z033.datum024.exponent
    Elkies28.K28Z033.datum022.root Elkies28.K28Z033.datum023.root Elkies28.K28Z033.datum024.root
    80439 80440 80441
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum022 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum022 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum022 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum023 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum023 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum023 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum024 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum024 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum024 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80441, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147088) =
      [(80439, 2), (80440, 2), (80441, 2)])

/-- Fully split scalar CSR row 147089, above 1027357. -/
theorem row_147089 : ordinaryPi (FullData.A.row (147089 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1027357) := ⟨Elkies28.K28Z033.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147089 : Fin 149155) 1027357
    Elkies28.K28Z033.datum025.translatedRoot Elkies28.K28Z033.datum026.translatedRoot Elkies28.K28Z033.datum027.translatedRoot
    Elkies28.K28Z033.datum025.exponent Elkies28.K28Z033.datum026.exponent Elkies28.K28Z033.datum027.exponent
    Elkies28.K28Z033.datum025.root Elkies28.K28Z033.datum026.root Elkies28.K28Z033.datum027.root
    80442 80443 80444
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum025 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum025 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum025 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum026 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum026 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum026 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum027 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum027 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum027 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80444, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147089) =
      [(80442, 2), (80443, 2), (80444, 2)])

/-- Fully split scalar CSR row 147090, above 1027483. -/
theorem row_147090 : ordinaryPi (FullData.A.row (147090 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1027483) := ⟨Elkies28.K28Z033.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147090 : Fin 149155) 1027483
    Elkies28.K28Z033.datum031.translatedRoot Elkies28.K28Z033.datum032.translatedRoot Elkies28.K28Z033.datum033.translatedRoot
    Elkies28.K28Z033.datum031.exponent Elkies28.K28Z033.datum032.exponent Elkies28.K28Z033.datum033.exponent
    Elkies28.K28Z033.datum031.root Elkies28.K28Z033.datum032.root Elkies28.K28Z033.datum033.root
    80448 80449 80450
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum031 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum031 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum031 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum032 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum032 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum032 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum033 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum033 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum033 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80450, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147090) =
      [(80448, 2), (80449, 2), (80450, 2)])

/-- Fully split scalar CSR row 147091, above 1027489. -/
theorem row_147091 : ordinaryPi (FullData.A.row (147091 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1027489) := ⟨Elkies28.K28Z033.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147091 : Fin 149155) 1027489
    Elkies28.K28Z033.datum035.translatedRoot Elkies28.K28Z033.datum036.translatedRoot Elkies28.K28Z033.datum037.translatedRoot
    Elkies28.K28Z033.datum035.exponent Elkies28.K28Z033.datum036.exponent Elkies28.K28Z033.datum037.exponent
    Elkies28.K28Z033.datum035.root Elkies28.K28Z033.datum036.root Elkies28.K28Z033.datum037.root
    80452 80453 80454
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum035 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum035 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum035 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum036 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum036 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum036 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum037 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum037 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum037 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80454, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147091) =
      [(80452, 2), (80453, 2), (80454, 2)])

/-- Fully split scalar CSR row 147092, above 1027519. -/
theorem row_147092 : ordinaryPi (FullData.A.row (147092 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1027519) := ⟨Elkies28.K28Z033.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147092 : Fin 149155) 1027519
    Elkies28.K28Z033.datum038.translatedRoot Elkies28.K28Z033.datum039.translatedRoot Elkies28.K28Z033.datum040.translatedRoot
    Elkies28.K28Z033.datum038.exponent Elkies28.K28Z033.datum039.exponent Elkies28.K28Z033.datum040.exponent
    Elkies28.K28Z033.datum038.root Elkies28.K28Z033.datum039.root Elkies28.K28Z033.datum040.root
    80455 80456 80457
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum038 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum038 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum038 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum039 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum039 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum039 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum040 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum040 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum040 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80457, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147092) =
      [(80455, 2), (80456, 2), (80457, 2)])

/-- Fully split scalar CSR row 147093, above 1027613. -/
theorem row_147093 : ordinaryPi (FullData.A.row (147093 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1027613) := ⟨Elkies28.K28Z033.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147093 : Fin 149155) 1027613
    Elkies28.K28Z033.datum045.translatedRoot Elkies28.K28Z033.datum046.translatedRoot Elkies28.K28Z033.datum047.translatedRoot
    Elkies28.K28Z033.datum045.exponent Elkies28.K28Z033.datum046.exponent Elkies28.K28Z033.datum047.exponent
    Elkies28.K28Z033.datum045.root Elkies28.K28Z033.datum046.root Elkies28.K28Z033.datum047.root
    80462 80463 80464
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum045 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum045 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum045 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum046 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum046 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum046 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum047 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum047 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum047 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80464, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147093) =
      [(80462, 2), (80463, 2), (80464, 2)])

/-- Fully split scalar CSR row 147094, above 1027757. -/
theorem row_147094 : ordinaryPi (FullData.A.row (147094 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1027757) := ⟨Elkies28.K28Z033.datum055.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147094 : Fin 149155) 1027757
    Elkies28.K28Z033.datum055.translatedRoot Elkies28.K28Z033.datum056.translatedRoot Elkies28.K28Z033.datum057.translatedRoot
    Elkies28.K28Z033.datum055.exponent Elkies28.K28Z033.datum056.exponent Elkies28.K28Z033.datum057.exponent
    Elkies28.K28Z033.datum055.root Elkies28.K28Z033.datum056.root Elkies28.K28Z033.datum057.root
    80472 80473 80474
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum055 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum055 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum055 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum056 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum056 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum056 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum057 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum057 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum057 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80474, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147094) =
      [(80472, 2), (80473, 2), (80474, 2)])

/-- Fully split scalar CSR row 147095, above 1027799. -/
theorem row_147095 : ordinaryPi (FullData.A.row (147095 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1027799) := ⟨Elkies28.K28Z033.datum060.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147095 : Fin 149155) 1027799
    Elkies28.K28Z033.datum060.translatedRoot Elkies28.K28Z033.datum061.translatedRoot Elkies28.K28Z033.datum062.translatedRoot
    Elkies28.K28Z033.datum060.exponent Elkies28.K28Z033.datum061.exponent Elkies28.K28Z033.datum062.exponent
    Elkies28.K28Z033.datum060.root Elkies28.K28Z033.datum061.root Elkies28.K28Z033.datum062.root
    80477 80478 80479
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum060 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum060 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum060 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80477, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum061 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum061 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum061 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum062 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum062 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum062 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80479, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147095) =
      [(80477, 2), (80478, 2), (80479, 2)])

/-- Fully split scalar CSR row 147096, above 1027841. -/
theorem row_147096 : ordinaryPi (FullData.A.row (147096 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1027841) := ⟨Elkies28.K28Z033.datum063.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147096 : Fin 149155) 1027841
    Elkies28.K28Z033.datum063.translatedRoot Elkies28.K28Z033.datum064.translatedRoot Elkies28.K28Z033.datum065.translatedRoot
    Elkies28.K28Z033.datum063.exponent Elkies28.K28Z033.datum064.exponent Elkies28.K28Z033.datum065.exponent
    Elkies28.K28Z033.datum063.root Elkies28.K28Z033.datum064.root Elkies28.K28Z033.datum065.root
    80480 80481 80482
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum063 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum063 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum063 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80480, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum064 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum064 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum064 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum065 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum065 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum065 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80482, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147096) =
      [(80480, 2), (80481, 2), (80482, 2)])

/-- Fully split scalar CSR row 147097, above 1028063. -/
theorem row_147097 : ordinaryPi (FullData.A.row (147097 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1028063) := ⟨Elkies28.K28Z033.datum073.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147097 : Fin 149155) 1028063
    Elkies28.K28Z033.datum073.translatedRoot Elkies28.K28Z033.datum074.translatedRoot Elkies28.K28Z033.datum075.translatedRoot
    Elkies28.K28Z033.datum073.exponent Elkies28.K28Z033.datum074.exponent Elkies28.K28Z033.datum075.exponent
    Elkies28.K28Z033.datum073.root Elkies28.K28Z033.datum074.root Elkies28.K28Z033.datum075.root
    80490 80491 80492
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum073 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum073 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum073 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80490, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum074 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum074 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum074 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80491, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum075 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum075 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum075 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80492, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147097) =
      [(80490, 2), (80491, 2), (80492, 2)])

/-- Fully split scalar CSR row 147098, above 1028081. -/
theorem row_147098 : ordinaryPi (FullData.A.row (147098 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1028081) := ⟨Elkies28.K28Z033.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147098 : Fin 149155) 1028081
    Elkies28.K28Z033.datum076.translatedRoot Elkies28.K28Z033.datum077.translatedRoot Elkies28.K28Z033.datum078.translatedRoot
    Elkies28.K28Z033.datum076.exponent Elkies28.K28Z033.datum077.exponent Elkies28.K28Z033.datum078.exponent
    Elkies28.K28Z033.datum076.root Elkies28.K28Z033.datum077.root Elkies28.K28Z033.datum078.root
    80493 80494 80495
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum076 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum076 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum076 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80493, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum077 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum077 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum077 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum078 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum078 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum078 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80495, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147098) =
      [(80493, 2), (80494, 2), (80495, 2)])

/-- Fully split scalar CSR row 147099, above 1028089. -/
theorem row_147099 : ordinaryPi (FullData.A.row (147099 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1028089) := ⟨Elkies28.K28Z033.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147099 : Fin 149155) 1028089
    Elkies28.K28Z033.datum079.translatedRoot Elkies28.K28Z033.datum080.translatedRoot Elkies28.K28Z033.datum081.translatedRoot
    Elkies28.K28Z033.datum079.exponent Elkies28.K28Z033.datum080.exponent Elkies28.K28Z033.datum081.exponent
    Elkies28.K28Z033.datum079.root Elkies28.K28Z033.datum080.root Elkies28.K28Z033.datum081.root
    80496 80497 80498
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum079 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum079 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum079 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum080 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum080 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum080 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80497, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum081 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum081 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum081 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80498, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147099) =
      [(80496, 2), (80497, 2), (80498, 2)])

/-- Fully split scalar CSR row 147100, above 1028117. -/
theorem row_147100 : ordinaryPi (FullData.A.row (147100 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1028117) := ⟨Elkies28.K28Z033.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147100 : Fin 149155) 1028117
    Elkies28.K28Z033.datum084.translatedRoot Elkies28.K28Z033.datum085.translatedRoot Elkies28.K28Z033.datum086.translatedRoot
    Elkies28.K28Z033.datum084.exponent Elkies28.K28Z033.datum085.exponent Elkies28.K28Z033.datum086.exponent
    Elkies28.K28Z033.datum084.root Elkies28.K28Z033.datum085.root Elkies28.K28Z033.datum086.root
    80501 80502 80503
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum084 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum084 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum084 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum085 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum085 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum085 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum086 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum086 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum086 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80503, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147100) =
      [(80501, 2), (80502, 2), (80503, 2)])

/-- Fully split scalar CSR row 147101, above 1028231. -/
theorem row_147101 : ordinaryPi (FullData.A.row (147101 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1028231) := ⟨Elkies28.K28Z033.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147101 : Fin 149155) 1028231
    Elkies28.K28Z033.datum094.translatedRoot Elkies28.K28Z033.datum095.translatedRoot Elkies28.K28Z033.datum096.translatedRoot
    Elkies28.K28Z033.datum094.exponent Elkies28.K28Z033.datum095.exponent Elkies28.K28Z033.datum096.exponent
    Elkies28.K28Z033.datum094.root Elkies28.K28Z033.datum095.root Elkies28.K28Z033.datum096.root
    80511 80512 80513
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum094 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum094 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum094 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum095 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum095 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum095 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum096 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum096 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum096 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80513, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147101) =
      [(80511, 2), (80512, 2), (80513, 2)])

/-- Fully split scalar CSR row 147102, above 1028309. -/
theorem row_147102 : ordinaryPi (FullData.A.row (147102 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1028309) := ⟨Elkies28.K28Z033.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147102 : Fin 149155) 1028309
    Elkies28.K28Z033.datum100.translatedRoot Elkies28.K28Z033.datum101.translatedRoot Elkies28.K28Z033.datum102.translatedRoot
    Elkies28.K28Z033.datum100.exponent Elkies28.K28Z033.datum101.exponent Elkies28.K28Z033.datum102.exponent
    Elkies28.K28Z033.datum100.root Elkies28.K28Z033.datum101.root Elkies28.K28Z033.datum102.root
    80517 80518 80519
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum100 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum100 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum100 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum101 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum101 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum101 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum102 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum102 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum102 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80519, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147102) =
      [(80517, 2), (80518, 2), (80519, 2)])

/-- Fully split scalar CSR row 147103, above 1028557. -/
theorem row_147103 : ordinaryPi (FullData.A.row (147103 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1028557) := ⟨Elkies28.K28Z033.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147103 : Fin 149155) 1028557
    Elkies28.K28Z033.datum111.translatedRoot Elkies28.K28Z033.datum112.translatedRoot Elkies28.K28Z033.datum113.translatedRoot
    Elkies28.K28Z033.datum111.exponent Elkies28.K28Z033.datum112.exponent Elkies28.K28Z033.datum113.exponent
    Elkies28.K28Z033.datum111.root Elkies28.K28Z033.datum112.root Elkies28.K28Z033.datum113.root
    80528 80529 80530
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum111 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum111 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum111 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum112 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum112 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum112 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80529, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum113 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum113 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum113 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80530, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147103) =
      [(80528, 2), (80529, 2), (80530, 2)])

/-- Fully split scalar CSR row 147104, above 1028561. -/
theorem row_147104 : ordinaryPi (FullData.A.row (147104 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1028561) := ⟨Elkies28.K28Z033.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147104 : Fin 149155) 1028561
    Elkies28.K28Z033.datum114.translatedRoot Elkies28.K28Z033.datum115.translatedRoot Elkies28.K28Z033.datum116.translatedRoot
    Elkies28.K28Z033.datum114.exponent Elkies28.K28Z033.datum115.exponent Elkies28.K28Z033.datum116.exponent
    Elkies28.K28Z033.datum114.root Elkies28.K28Z033.datum115.root Elkies28.K28Z033.datum116.root
    80531 80532 80533
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum114 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum114 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum114 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum115 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum115 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum115 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum116 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum116 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum116 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80533, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147104) =
      [(80531, 2), (80532, 2), (80533, 2)])

/-- Fully split scalar CSR row 147105, above 1028597. -/
theorem row_147105 : ordinaryPi (FullData.A.row (147105 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1028597) := ⟨Elkies28.K28Z033.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147105 : Fin 149155) 1028597
    Elkies28.K28Z033.datum119.translatedRoot Elkies28.K28Z033.datum120.translatedRoot Elkies28.K28Z033.datum121.translatedRoot
    Elkies28.K28Z033.datum119.exponent Elkies28.K28Z033.datum120.exponent Elkies28.K28Z033.datum121.exponent
    Elkies28.K28Z033.datum119.root Elkies28.K28Z033.datum120.root Elkies28.K28Z033.datum121.root
    80536 80537 80538
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum119 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum119 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum119 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum120 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum120 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum120 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum121 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum121 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum121 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80538, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147105) =
      [(80536, 2), (80537, 2), (80538, 2)])

/-- Fully split scalar CSR row 147106, above 1028749. -/
theorem row_147106 : ordinaryPi (FullData.A.row (147106 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1028749) := ⟨Elkies28.K28Z033.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147106 : Fin 149155) 1028749
    Elkies28.K28Z033.datum127.translatedRoot Elkies28.K28Z033.datum128.translatedRoot Elkies28.K28Z033.datum129.translatedRoot
    Elkies28.K28Z033.datum127.exponent Elkies28.K28Z033.datum128.exponent Elkies28.K28Z033.datum129.exponent
    Elkies28.K28Z033.datum127.root Elkies28.K28Z033.datum128.root Elkies28.K28Z033.datum129.root
    80544 80545 80546
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum127 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum127 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum127 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum128 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum128 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum128 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum129 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum129 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum129 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80546, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147106) =
      [(80544, 2), (80545, 2), (80546, 2)])

/-- Fully split scalar CSR row 147107, above 1028777. -/
theorem row_147107 : ordinaryPi (FullData.A.row (147107 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1028777) := ⟨Elkies28.K28Z033.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147107 : Fin 149155) 1028777
    Elkies28.K28Z033.datum132.translatedRoot Elkies28.K28Z033.datum133.translatedRoot Elkies28.K28Z033.datum134.translatedRoot
    Elkies28.K28Z033.datum132.exponent Elkies28.K28Z033.datum133.exponent Elkies28.K28Z033.datum134.exponent
    Elkies28.K28Z033.datum132.root Elkies28.K28Z033.datum133.root Elkies28.K28Z033.datum134.root
    80549 80550 80551
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum132 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum132 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum132 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum133 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum133 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum133 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum134 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum134 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum134 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80551, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147107) =
      [(80549, 2), (80550, 2), (80551, 2)])

/-- Fully split scalar CSR row 147108, above 1028843. -/
theorem row_147108 : ordinaryPi (FullData.A.row (147108 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1028843) := ⟨Elkies28.K28Z033.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147108 : Fin 149155) 1028843
    Elkies28.K28Z033.datum138.translatedRoot Elkies28.K28Z033.datum139.translatedRoot Elkies28.K28Z033.datum140.translatedRoot
    Elkies28.K28Z033.datum138.exponent Elkies28.K28Z033.datum139.exponent Elkies28.K28Z033.datum140.exponent
    Elkies28.K28Z033.datum138.root Elkies28.K28Z033.datum139.root Elkies28.K28Z033.datum140.root
    80555 80556 80557
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum138 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum138 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum138 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum139 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum139 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum139 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum140 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum140 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum140 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80557, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147108) =
      [(80555, 2), (80556, 2), (80557, 2)])

/-- Fully split scalar CSR row 147109, above 1028893. -/
theorem row_147109 : ordinaryPi (FullData.A.row (147109 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1028893) := ⟨Elkies28.K28Z033.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147109 : Fin 149155) 1028893
    Elkies28.K28Z033.datum141.translatedRoot Elkies28.K28Z033.datum142.translatedRoot Elkies28.K28Z033.datum143.translatedRoot
    Elkies28.K28Z033.datum141.exponent Elkies28.K28Z033.datum142.exponent Elkies28.K28Z033.datum143.exponent
    Elkies28.K28Z033.datum141.root Elkies28.K28Z033.datum142.root Elkies28.K28Z033.datum143.root
    80558 80559 80560
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum141 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum141 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum141 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum142 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum142 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum142 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum143 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum143 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum143 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80560, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147109) =
      [(80558, 2), (80559, 2), (80560, 2)])

/-- Fully split scalar CSR row 147110, above 1028903. -/
theorem row_147110 : ordinaryPi (FullData.A.row (147110 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1028903) := ⟨Elkies28.K28Z033.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147110 : Fin 149155) 1028903
    Elkies28.K28Z033.datum144.translatedRoot Elkies28.K28Z033.datum145.translatedRoot Elkies28.K28Z033.datum146.translatedRoot
    Elkies28.K28Z033.datum144.exponent Elkies28.K28Z033.datum145.exponent Elkies28.K28Z033.datum146.exponent
    Elkies28.K28Z033.datum144.root Elkies28.K28Z033.datum145.root Elkies28.K28Z033.datum146.root
    80561 80562 80563
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum144 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum144 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum144 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum145 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum145 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum145 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum146 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum146 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum146 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80563, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147110) =
      [(80561, 2), (80562, 2), (80563, 2)])

/-- Fully split scalar CSR row 147111, above 1029103. -/
theorem row_147111 : ordinaryPi (FullData.A.row (147111 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1029103) := ⟨Elkies28.K28Z033.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147111 : Fin 149155) 1029103
    Elkies28.K28Z033.datum154.translatedRoot Elkies28.K28Z033.datum155.translatedRoot Elkies28.K28Z033.datum156.translatedRoot
    Elkies28.K28Z033.datum154.exponent Elkies28.K28Z033.datum155.exponent Elkies28.K28Z033.datum156.exponent
    Elkies28.K28Z033.datum154.root Elkies28.K28Z033.datum155.root Elkies28.K28Z033.datum156.root
    80571 80572 80573
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum154 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum154 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum154 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum155 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum155 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum155 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum156 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum156 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum156 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80573, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147111) =
      [(80571, 2), (80572, 2), (80573, 2)])

/-- Fully split scalar CSR row 147112, above 1029263. -/
theorem row_147112 : ordinaryPi (FullData.A.row (147112 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1029263) := ⟨Elkies28.K28Z033.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147112 : Fin 149155) 1029263
    Elkies28.K28Z033.datum165.translatedRoot Elkies28.K28Z033.datum166.translatedRoot Elkies28.K28Z033.datum167.translatedRoot
    Elkies28.K28Z033.datum165.exponent Elkies28.K28Z033.datum166.exponent Elkies28.K28Z033.datum167.exponent
    Elkies28.K28Z033.datum165.root Elkies28.K28Z033.datum166.root Elkies28.K28Z033.datum167.root
    80582 80583 80584
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum165 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum165 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum165 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum166 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum166 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum166 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum167 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum167 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum167 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80584, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147112) =
      [(80582, 2), (80583, 2), (80584, 2)])

/-- Fully split scalar CSR row 147113, above 1029331. -/
theorem row_147113 : ordinaryPi (FullData.A.row (147113 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1029331) := ⟨Elkies28.K28Z033.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147113 : Fin 149155) 1029331
    Elkies28.K28Z033.datum170.translatedRoot Elkies28.K28Z033.datum171.translatedRoot Elkies28.K28Z033.datum172.translatedRoot
    Elkies28.K28Z033.datum170.exponent Elkies28.K28Z033.datum171.exponent Elkies28.K28Z033.datum172.exponent
    Elkies28.K28Z033.datum170.root Elkies28.K28Z033.datum171.root Elkies28.K28Z033.datum172.root
    80587 80588 80589
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum170 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum170 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum170 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80587, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum171 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum171 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum171 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80588, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum172 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum172 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum172 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80589, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147113) =
      [(80587, 2), (80588, 2), (80589, 2)])

/-- Fully split scalar CSR row 147114, above 1029403. -/
theorem row_147114 : ordinaryPi (FullData.A.row (147114 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1029403) := ⟨Elkies28.K28Z033.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147114 : Fin 149155) 1029403
    Elkies28.K28Z033.datum176.translatedRoot Elkies28.K28Z033.datum177.translatedRoot Elkies28.K28Z033.datum178.translatedRoot
    Elkies28.K28Z033.datum176.exponent Elkies28.K28Z033.datum177.exponent Elkies28.K28Z033.datum178.exponent
    Elkies28.K28Z033.datum176.root Elkies28.K28Z033.datum177.root Elkies28.K28Z033.datum178.root
    80593 80594 80595
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum176 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum176 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum176 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum177 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum177 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum177 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum178 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum178 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum178 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80595, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147114) =
      [(80593, 2), (80594, 2), (80595, 2)])

/-- Fully split scalar CSR row 147115, above 1029407. -/
theorem row_147115 : ordinaryPi (FullData.A.row (147115 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1029407) := ⟨Elkies28.K28Z033.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147115 : Fin 149155) 1029407
    Elkies28.K28Z033.datum179.translatedRoot Elkies28.K28Z033.datum180.translatedRoot Elkies28.K28Z033.datum181.translatedRoot
    Elkies28.K28Z033.datum179.exponent Elkies28.K28Z033.datum180.exponent Elkies28.K28Z033.datum181.exponent
    Elkies28.K28Z033.datum179.root Elkies28.K28Z033.datum180.root Elkies28.K28Z033.datum181.root
    80596 80597 80598
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum179 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum179 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum179 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum180 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum180 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum180 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum181 ∈ Elkies28.K28C402.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum181 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum181 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80598, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147115) =
      [(80596, 2), (80597, 2), (80598, 2)])

/-- Fully split scalar CSR row 147116, above 1029481. -/
theorem row_147116 : ordinaryPi (FullData.A.row (147116 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1029481) := ⟨Elkies28.K28Z033.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147116 : Fin 149155) 1029481
    Elkies28.K28Z033.datum185.translatedRoot Elkies28.K28Z033.datum186.translatedRoot Elkies28.K28Z033.datum187.translatedRoot
    Elkies28.K28Z033.datum185.exponent Elkies28.K28Z033.datum186.exponent Elkies28.K28Z033.datum187.exponent
    Elkies28.K28Z033.datum185.root Elkies28.K28Z033.datum186.root Elkies28.K28Z033.datum187.root
    80602 80603 80604
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum185 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum185 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum185 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum186 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum186 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum186 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum187 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum187 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum187 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80604, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147116) =
      [(80602, 2), (80603, 2), (80604, 2)])

/-- Fully split scalar CSR row 147117, above 1029487. -/
theorem row_147117 : ordinaryPi (FullData.A.row (147117 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1029487) := ⟨Elkies28.K28Z033.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147117 : Fin 149155) 1029487
    Elkies28.K28Z033.datum188.translatedRoot Elkies28.K28Z033.datum189.translatedRoot Elkies28.K28Z033.datum190.translatedRoot
    Elkies28.K28Z033.datum188.exponent Elkies28.K28Z033.datum189.exponent Elkies28.K28Z033.datum190.exponent
    Elkies28.K28Z033.datum188.root Elkies28.K28Z033.datum189.root Elkies28.K28Z033.datum190.root
    80605 80606 80607
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum188 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum188 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum188 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum189 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum189 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum189 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum190 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum190 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum190 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80607, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147117) =
      [(80605, 2), (80606, 2), (80607, 2)])

/-- Fully split scalar CSR row 147118, above 1029533. -/
theorem row_147118 : ordinaryPi (FullData.A.row (147118 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1029533) := ⟨Elkies28.K28Z033.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147118 : Fin 149155) 1029533
    Elkies28.K28Z033.datum192.translatedRoot Elkies28.K28Z033.datum193.translatedRoot Elkies28.K28Z033.datum194.translatedRoot
    Elkies28.K28Z033.datum192.exponent Elkies28.K28Z033.datum193.exponent Elkies28.K28Z033.datum194.exponent
    Elkies28.K28Z033.datum192.root Elkies28.K28Z033.datum193.root Elkies28.K28Z033.datum194.root
    80609 80610 80611
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum192 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum192 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum192 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum193 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum193 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum193 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80610, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum194 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum194 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum194 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80611, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147118) =
      [(80609, 2), (80610, 2), (80611, 2)])

/-- Fully split scalar CSR row 147119, above 1029697. -/
theorem row_147119 : ordinaryPi (FullData.A.row (147119 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1029697) := ⟨Elkies28.K28Z033.datum205.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147119 : Fin 149155) 1029697
    Elkies28.K28Z033.datum205.translatedRoot Elkies28.K28Z033.datum206.translatedRoot Elkies28.K28Z033.datum207.translatedRoot
    Elkies28.K28Z033.datum205.exponent Elkies28.K28Z033.datum206.exponent Elkies28.K28Z033.datum207.exponent
    Elkies28.K28Z033.datum205.root Elkies28.K28Z033.datum206.root Elkies28.K28Z033.datum207.root
    80622 80623 80624
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum205 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum205 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum205 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum206 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum206 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum206 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum207 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum207 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum207 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80624, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147119) =
      [(80622, 2), (80623, 2), (80624, 2)])

/-- Fully split scalar CSR row 147120, above 1029841. -/
theorem row_147120 : ordinaryPi (FullData.A.row (147120 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1029841) := ⟨Elkies28.K28Z033.datum212.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147120 : Fin 149155) 1029841
    Elkies28.K28Z033.datum212.translatedRoot Elkies28.K28Z033.datum213.translatedRoot Elkies28.K28Z033.datum214.translatedRoot
    Elkies28.K28Z033.datum212.exponent Elkies28.K28Z033.datum213.exponent Elkies28.K28Z033.datum214.exponent
    Elkies28.K28Z033.datum212.root Elkies28.K28Z033.datum213.root Elkies28.K28Z033.datum214.root
    80629 80630 80631
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum212 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum212 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum212 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum213 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum213 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum213 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum214 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum214 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum214 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80631, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147120) =
      [(80629, 2), (80630, 2), (80631, 2)])

/-- Fully split scalar CSR row 147121, above 1029967. -/
theorem row_147121 : ordinaryPi (FullData.A.row (147121 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1029967) := ⟨Elkies28.K28Z033.datum221.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147121 : Fin 149155) 1029967
    Elkies28.K28Z033.datum221.translatedRoot Elkies28.K28Z033.datum222.translatedRoot Elkies28.K28Z033.datum223.translatedRoot
    Elkies28.K28Z033.datum221.exponent Elkies28.K28Z033.datum222.exponent Elkies28.K28Z033.datum223.exponent
    Elkies28.K28Z033.datum221.root Elkies28.K28Z033.datum222.root Elkies28.K28Z033.datum223.root
    80638 80639 80640
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum221 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum221 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum221 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum222 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum222 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum222 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum223 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum223 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum223 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80640, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147121) =
      [(80638, 2), (80639, 2), (80640, 2)])

/-- Fully split scalar CSR row 147122, above 1030019. -/
theorem row_147122 : ordinaryPi (FullData.A.row (147122 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1030019) := ⟨Elkies28.K28Z033.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147122 : Fin 149155) 1030019
    Elkies28.K28Z033.datum224.translatedRoot Elkies28.K28Z033.datum225.translatedRoot Elkies28.K28Z033.datum226.translatedRoot
    Elkies28.K28Z033.datum224.exponent Elkies28.K28Z033.datum225.exponent Elkies28.K28Z033.datum226.exponent
    Elkies28.K28Z033.datum224.root Elkies28.K28Z033.datum225.root Elkies28.K28Z033.datum226.root
    80641 80642 80643
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum224 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum224 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum224 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum225 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum225 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum225 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum226 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum226 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum226 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80643, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147122) =
      [(80641, 2), (80642, 2), (80643, 2)])

/-- Fully split scalar CSR row 147123, above 1030349. -/
theorem row_147123 : ordinaryPi (FullData.A.row (147123 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1030349) := ⟨Elkies28.K28Z033.datum240.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147123 : Fin 149155) 1030349
    Elkies28.K28Z033.datum240.translatedRoot Elkies28.K28Z033.datum241.translatedRoot Elkies28.K28Z033.datum242.translatedRoot
    Elkies28.K28Z033.datum240.exponent Elkies28.K28Z033.datum241.exponent Elkies28.K28Z033.datum242.exponent
    Elkies28.K28Z033.datum240.root Elkies28.K28Z033.datum241.root Elkies28.K28Z033.datum242.root
    80657 80658 80659
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum240 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum240 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum240 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80657, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum241 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum241 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum241 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80658, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum242 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum242 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum242 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80659, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147123) =
      [(80657, 2), (80658, 2), (80659, 2)])

/-- Fully split scalar CSR row 147124, above 1030441. -/
theorem row_147124 : ordinaryPi (FullData.A.row (147124 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1030441) := ⟨Elkies28.K28Z033.datum248.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147124 : Fin 149155) 1030441
    Elkies28.K28Z033.datum248.translatedRoot Elkies28.K28Z033.datum249.translatedRoot Elkies28.K28Z033.datum250.translatedRoot
    Elkies28.K28Z033.datum248.exponent Elkies28.K28Z033.datum249.exponent Elkies28.K28Z033.datum250.exponent
    Elkies28.K28Z033.datum248.root Elkies28.K28Z033.datum249.root Elkies28.K28Z033.datum250.root
    80665 80666 80667
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum248 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum248 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum248 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum249 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum249 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum249 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum250 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum250 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum250 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80667, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147124) =
      [(80665, 2), (80666, 2), (80667, 2)])

/-- Fully split scalar CSR row 147125, above 1030571. -/
theorem row_147125 : ordinaryPi (FullData.A.row (147125 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1030571) := ⟨Elkies28.K28Z033.datum253.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147125 : Fin 149155) 1030571
    Elkies28.K28Z033.datum253.translatedRoot Elkies28.K28Z033.datum254.translatedRoot Elkies28.K28Z033.datum255.translatedRoot
    Elkies28.K28Z033.datum253.exponent Elkies28.K28Z033.datum254.exponent Elkies28.K28Z033.datum255.exponent
    Elkies28.K28Z033.datum253.root Elkies28.K28Z033.datum254.root Elkies28.K28Z033.datum255.root
    80670 80671 80672
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum253 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum253 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum253 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum254 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum254 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum254 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum255 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum255 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum255 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80672, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147125) =
      [(80670, 2), (80671, 2), (80672, 2)])

/-- Fully split scalar CSR row 147126, above 1030739. -/
theorem row_147126 : ordinaryPi (FullData.A.row (147126 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1030739) := ⟨Elkies28.K28Z033.datum262.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147126 : Fin 149155) 1030739
    Elkies28.K28Z033.datum262.translatedRoot Elkies28.K28Z033.datum263.translatedRoot Elkies28.K28Z033.datum264.translatedRoot
    Elkies28.K28Z033.datum262.exponent Elkies28.K28Z033.datum263.exponent Elkies28.K28Z033.datum264.exponent
    Elkies28.K28Z033.datum262.root Elkies28.K28Z033.datum263.root Elkies28.K28Z033.datum264.root
    80679 80680 80681
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum262 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum262 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum262 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80679, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum263 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum263 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum263 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum264 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum264 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum264 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80681, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147126) =
      [(80679, 2), (80680, 2), (80681, 2)])

/-- Fully split scalar CSR row 147127, above 1030889. -/
theorem row_147127 : ordinaryPi (FullData.A.row (147127 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1030889) := ⟨Elkies28.K28Z033.datum273.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147127 : Fin 149155) 1030889
    Elkies28.K28Z033.datum273.translatedRoot Elkies28.K28Z033.datum274.translatedRoot Elkies28.K28Z033.datum275.translatedRoot
    Elkies28.K28Z033.datum273.exponent Elkies28.K28Z033.datum274.exponent Elkies28.K28Z033.datum275.exponent
    Elkies28.K28Z033.datum273.root Elkies28.K28Z033.datum274.root Elkies28.K28Z033.datum275.root
    80690 80691 80692
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum273 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum273 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum273 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum274 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum274 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum274 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum275 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum275 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum275 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80692, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147127) =
      [(80690, 2), (80691, 2), (80692, 2)])

/-- Fully split scalar CSR row 147128, above 1030951. -/
theorem row_147128 : ordinaryPi (FullData.A.row (147128 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1030951) := ⟨Elkies28.K28Z033.datum278.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147128 : Fin 149155) 1030951
    Elkies28.K28Z033.datum278.translatedRoot Elkies28.K28Z033.datum279.translatedRoot Elkies28.K28Z033.datum280.translatedRoot
    Elkies28.K28Z033.datum278.exponent Elkies28.K28Z033.datum279.exponent Elkies28.K28Z033.datum280.exponent
    Elkies28.K28Z033.datum278.root Elkies28.K28Z033.datum279.root Elkies28.K28Z033.datum280.root
    80695 80696 80697
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum278 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum278 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum278 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum279 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum279 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum279 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum280 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum280 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum280 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80697, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147128) =
      [(80695, 2), (80696, 2), (80697, 2)])

/-- Fully split scalar CSR row 147129, above 1031003. -/
theorem row_147129 : ordinaryPi (FullData.A.row (147129 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1031003) := ⟨Elkies28.K28Z033.datum283.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147129 : Fin 149155) 1031003
    Elkies28.K28Z033.datum283.translatedRoot Elkies28.K28Z033.datum284.translatedRoot Elkies28.K28Z033.datum285.translatedRoot
    Elkies28.K28Z033.datum283.exponent Elkies28.K28Z033.datum284.exponent Elkies28.K28Z033.datum285.exponent
    Elkies28.K28Z033.datum283.root Elkies28.K28Z033.datum284.root Elkies28.K28Z033.datum285.root
    80700 80701 80702
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum283 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum283 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum283 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum284 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum284 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum284 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum285 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum285 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum285 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80702, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147129) =
      [(80700, 2), (80701, 2), (80702, 2)])

/-- Fully split scalar CSR row 147130, above 1031057. -/
theorem row_147130 : ordinaryPi (FullData.A.row (147130 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1031057) := ⟨Elkies28.K28Z033.datum287.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147130 : Fin 149155) 1031057
    Elkies28.K28Z033.datum287.translatedRoot Elkies28.K28Z033.datum288.translatedRoot Elkies28.K28Z033.datum289.translatedRoot
    Elkies28.K28Z033.datum287.exponent Elkies28.K28Z033.datum288.exponent Elkies28.K28Z033.datum289.exponent
    Elkies28.K28Z033.datum287.root Elkies28.K28Z033.datum288.root Elkies28.K28Z033.datum289.root
    80704 80705 80706
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum287 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum287 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum287 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum288 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum288 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum288 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum289 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum289 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum289 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80706, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147130) =
      [(80704, 2), (80705, 2), (80706, 2)])

/-- Fully split scalar CSR row 147131, above 1031119. -/
theorem row_147131 : ordinaryPi (FullData.A.row (147131 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1031119) := ⟨Elkies28.K28Z033.datum292.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147131 : Fin 149155) 1031119
    Elkies28.K28Z033.datum292.translatedRoot Elkies28.K28Z033.datum293.translatedRoot Elkies28.K28Z033.datum294.translatedRoot
    Elkies28.K28Z033.datum292.exponent Elkies28.K28Z033.datum293.exponent Elkies28.K28Z033.datum294.exponent
    Elkies28.K28Z033.datum292.root Elkies28.K28Z033.datum293.root Elkies28.K28Z033.datum294.root
    80709 80710 80711
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum292 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum292 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum292 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum293 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum293 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum293 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum294 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum294 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum294 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80711, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147131) =
      [(80709, 2), (80710, 2), (80711, 2)])

/-- Fully split scalar CSR row 147132, above 1031161. -/
theorem row_147132 : ordinaryPi (FullData.A.row (147132 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1031161) := ⟨Elkies28.K28Z033.datum295.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147132 : Fin 149155) 1031161
    Elkies28.K28Z033.datum295.translatedRoot Elkies28.K28Z033.datum296.translatedRoot Elkies28.K28Z033.datum297.translatedRoot
    Elkies28.K28Z033.datum295.exponent Elkies28.K28Z033.datum296.exponent Elkies28.K28Z033.datum297.exponent
    Elkies28.K28Z033.datum295.root Elkies28.K28Z033.datum296.root Elkies28.K28Z033.datum297.root
    80712 80713 80714
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum295 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum295 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum295 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum296 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum296 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum296 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80713, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum297 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum297 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum297 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80714, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147132) =
      [(80712, 2), (80713, 2), (80714, 2)])

/-- Fully split scalar CSR row 147133, above 1031231. -/
theorem row_147133 : ordinaryPi (FullData.A.row (147133 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1031231) := ⟨Elkies28.K28Z033.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147133 : Fin 149155) 1031231
    Elkies28.K28Z033.datum298.translatedRoot Elkies28.K28Z033.datum299.translatedRoot Elkies28.K28Z033.datum300.translatedRoot
    Elkies28.K28Z033.datum298.exponent Elkies28.K28Z033.datum299.exponent Elkies28.K28Z033.datum300.exponent
    Elkies28.K28Z033.datum298.root Elkies28.K28Z033.datum299.root Elkies28.K28Z033.datum300.root
    80715 80716 80717
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum298 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum298 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum298 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum299 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum299 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum299 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum300 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum300 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum300 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80717, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147133) =
      [(80715, 2), (80716, 2), (80717, 2)])

/-- Fully split scalar CSR row 147134, above 1031399. -/
theorem row_147134 : ordinaryPi (FullData.A.row (147134 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1031399) := ⟨Elkies28.K28Z033.datum306.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147134 : Fin 149155) 1031399
    Elkies28.K28Z033.datum306.translatedRoot Elkies28.K28Z033.datum307.translatedRoot Elkies28.K28Z033.datum308.translatedRoot
    Elkies28.K28Z033.datum306.exponent Elkies28.K28Z033.datum307.exponent Elkies28.K28Z033.datum308.exponent
    Elkies28.K28Z033.datum306.root Elkies28.K28Z033.datum307.root Elkies28.K28Z033.datum308.root
    80723 80724 80725
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum306 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum306 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum306 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum307 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum307 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum307 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum308 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum308 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum308 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80725, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147134) =
      [(80723, 2), (80724, 2), (80725, 2)])

/-- Fully split scalar CSR row 147135, above 1031531. -/
theorem row_147135 : ordinaryPi (FullData.A.row (147135 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1031531) := ⟨Elkies28.K28Z033.datum315.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147135 : Fin 149155) 1031531
    Elkies28.K28Z033.datum315.translatedRoot Elkies28.K28Z033.datum316.translatedRoot Elkies28.K28Z033.datum317.translatedRoot
    Elkies28.K28Z033.datum315.exponent Elkies28.K28Z033.datum316.exponent Elkies28.K28Z033.datum317.exponent
    Elkies28.K28Z033.datum315.root Elkies28.K28Z033.datum316.root Elkies28.K28Z033.datum317.root
    80732 80733 80734
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum315 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum315 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum315 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum316 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum316 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum316 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum317 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum317 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum317 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80734, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147135) =
      [(80732, 2), (80733, 2), (80734, 2)])

/-- Fully split scalar CSR row 147136, above 1031813. -/
theorem row_147136 : ordinaryPi (FullData.A.row (147136 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1031813) := ⟨Elkies28.K28Z033.datum331.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147136 : Fin 149155) 1031813
    Elkies28.K28Z033.datum331.translatedRoot Elkies28.K28Z033.datum332.translatedRoot Elkies28.K28Z033.datum333.translatedRoot
    Elkies28.K28Z033.datum331.exponent Elkies28.K28Z033.datum332.exponent Elkies28.K28Z033.datum333.exponent
    Elkies28.K28Z033.datum331.root Elkies28.K28Z033.datum332.root Elkies28.K28Z033.datum333.root
    80748 80749 80750
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum331 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum331 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum331 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum332 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum332 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum332 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80749, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum333 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum333 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum333 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80750, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147136) =
      [(80748, 2), (80749, 2), (80750, 2)])

/-- Fully split scalar CSR row 147137, above 1031869. -/
theorem row_147137 : ordinaryPi (FullData.A.row (147137 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1031869) := ⟨Elkies28.K28Z033.datum336.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147137 : Fin 149155) 1031869
    Elkies28.K28Z033.datum336.translatedRoot Elkies28.K28Z033.datum337.translatedRoot Elkies28.K28Z033.datum338.translatedRoot
    Elkies28.K28Z033.datum336.exponent Elkies28.K28Z033.datum337.exponent Elkies28.K28Z033.datum338.exponent
    Elkies28.K28Z033.datum336.root Elkies28.K28Z033.datum337.root Elkies28.K28Z033.datum338.root
    80753 80754 80755
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum336 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum336 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum336 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum337 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum337 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum337 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum338 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum338 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum338 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80755, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147137) =
      [(80753, 2), (80754, 2), (80755, 2)])

/-- Fully split scalar CSR row 147138, above 1031999. -/
theorem row_147138 : ordinaryPi (FullData.A.row (147138 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1031999) := ⟨Elkies28.K28Z033.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147138 : Fin 149155) 1031999
    Elkies28.K28Z033.datum340.translatedRoot Elkies28.K28Z033.datum341.translatedRoot Elkies28.K28Z033.datum342.translatedRoot
    Elkies28.K28Z033.datum340.exponent Elkies28.K28Z033.datum341.exponent Elkies28.K28Z033.datum342.exponent
    Elkies28.K28Z033.datum340.root Elkies28.K28Z033.datum341.root Elkies28.K28Z033.datum342.root
    80757 80758 80759
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum340 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum340 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum340 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum341 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum341 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum341 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum342 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum342 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum342 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80759, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147138) =
      [(80757, 2), (80758, 2), (80759, 2)])

/-- Fully split scalar CSR row 147139, above 1032049. -/
theorem row_147139 : ordinaryPi (FullData.A.row (147139 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1032049) := ⟨Elkies28.K28Z033.datum345.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147139 : Fin 149155) 1032049
    Elkies28.K28Z033.datum345.translatedRoot Elkies28.K28Z033.datum346.translatedRoot Elkies28.K28Z033.datum347.translatedRoot
    Elkies28.K28Z033.datum345.exponent Elkies28.K28Z033.datum346.exponent Elkies28.K28Z033.datum347.exponent
    Elkies28.K28Z033.datum345.root Elkies28.K28Z033.datum346.root Elkies28.K28Z033.datum347.root
    80762 80763 80764
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum345 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum345 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum345 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum346 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum346 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum346 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum347 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum347 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum347 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80764, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147139) =
      [(80762, 2), (80763, 2), (80764, 2)])

/-- Fully split scalar CSR row 147140, above 1032131. -/
theorem row_147140 : ordinaryPi (FullData.A.row (147140 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1032131) := ⟨Elkies28.K28Z033.datum350.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147140 : Fin 149155) 1032131
    Elkies28.K28Z033.datum350.translatedRoot Elkies28.K28Z033.datum351.translatedRoot Elkies28.K28Z033.datum352.translatedRoot
    Elkies28.K28Z033.datum350.exponent Elkies28.K28Z033.datum351.exponent Elkies28.K28Z033.datum352.exponent
    Elkies28.K28Z033.datum350.root Elkies28.K28Z033.datum351.root Elkies28.K28Z033.datum352.root
    80767 80768 80769
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum350 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum350 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum350 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80767, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum351 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum351 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum351 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80768, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum352 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum352 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum352 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80769, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147140) =
      [(80767, 2), (80768, 2), (80769, 2)])

/-- Fully split scalar CSR row 147141, above 1032221. -/
theorem row_147141 : ordinaryPi (FullData.A.row (147141 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1032221) := ⟨Elkies28.K28Z033.datum354.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147141 : Fin 149155) 1032221
    Elkies28.K28Z033.datum354.translatedRoot Elkies28.K28Z033.datum355.translatedRoot Elkies28.K28Z033.datum356.translatedRoot
    Elkies28.K28Z033.datum354.exponent Elkies28.K28Z033.datum355.exponent Elkies28.K28Z033.datum356.exponent
    Elkies28.K28Z033.datum354.root Elkies28.K28Z033.datum355.root Elkies28.K28Z033.datum356.root
    80771 80772 80773
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum354 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum354 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum354 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80771, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum355 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum355 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum355 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum356 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum356 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum356 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80773, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147141) =
      [(80771, 2), (80772, 2), (80773, 2)])

/-- Fully split scalar CSR row 147142, above 1032349. -/
theorem row_147142 : ordinaryPi (FullData.A.row (147142 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1032349) := ⟨Elkies28.K28Z033.datum361.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147142 : Fin 149155) 1032349
    Elkies28.K28Z033.datum361.translatedRoot Elkies28.K28Z033.datum362.translatedRoot Elkies28.K28Z033.datum363.translatedRoot
    Elkies28.K28Z033.datum361.exponent Elkies28.K28Z033.datum362.exponent Elkies28.K28Z033.datum363.exponent
    Elkies28.K28Z033.datum361.root Elkies28.K28Z033.datum362.root Elkies28.K28Z033.datum363.root
    80778 80779 80780
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum361 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum361 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum361 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum362 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum362 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum362 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum363 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum363 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum363 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80780, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147142) =
      [(80778, 2), (80779, 2), (80780, 2)])

/-- Fully split scalar CSR row 147143, above 1032391. -/
theorem row_147143 : ordinaryPi (FullData.A.row (147143 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1032391) := ⟨Elkies28.K28Z033.datum365.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147143 : Fin 149155) 1032391
    Elkies28.K28Z033.datum365.translatedRoot Elkies28.K28Z033.datum366.translatedRoot Elkies28.K28Z033.datum367.translatedRoot
    Elkies28.K28Z033.datum365.exponent Elkies28.K28Z033.datum366.exponent Elkies28.K28Z033.datum367.exponent
    Elkies28.K28Z033.datum365.root Elkies28.K28Z033.datum366.root Elkies28.K28Z033.datum367.root
    80782 80783 80784
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum365 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum365 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum365 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum366 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum366 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum366 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80783, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum367 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum367 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum367 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80784, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147143) =
      [(80782, 2), (80783, 2), (80784, 2)])

/-- Fully split scalar CSR row 147144, above 1032397. -/
theorem row_147144 : ordinaryPi (FullData.A.row (147144 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1032397) := ⟨Elkies28.K28Z033.datum368.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147144 : Fin 149155) 1032397
    Elkies28.K28Z033.datum368.translatedRoot Elkies28.K28Z033.datum369.translatedRoot Elkies28.K28Z033.datum370.translatedRoot
    Elkies28.K28Z033.datum368.exponent Elkies28.K28Z033.datum369.exponent Elkies28.K28Z033.datum370.exponent
    Elkies28.K28Z033.datum368.root Elkies28.K28Z033.datum369.root Elkies28.K28Z033.datum370.root
    80785 80786 80787
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum368 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum368 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum368 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum369 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum369 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum369 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum370 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum370 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum370 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80787, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147144) =
      [(80785, 2), (80786, 2), (80787, 2)])

/-- Fully split scalar CSR row 147145, above 1032583. -/
theorem row_147145 : ordinaryPi (FullData.A.row (147145 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1032583) := ⟨Elkies28.K28Z033.datum380.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147145 : Fin 149155) 1032583
    Elkies28.K28Z033.datum380.translatedRoot Elkies28.K28Z033.datum381.translatedRoot Elkies28.K28Z033.datum382.translatedRoot
    Elkies28.K28Z033.datum380.exponent Elkies28.K28Z033.datum381.exponent Elkies28.K28Z033.datum382.exponent
    Elkies28.K28Z033.datum380.root Elkies28.K28Z033.datum381.root Elkies28.K28Z033.datum382.root
    80797 80798 80799
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum380 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum380 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum380 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum381 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum381 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum381 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum382 ∈ Elkies28.K28C403.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum382 ∈ Elkies28.K28T00N050.rawData := by
        rw [Elkies28.K28T00N050.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum382 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z033.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨80799, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147145) =
      [(80797, 2), (80798, 2), (80799, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
